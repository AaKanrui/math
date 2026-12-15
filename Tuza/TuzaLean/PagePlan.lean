import TuzaLean.PageApexChoice

/-! Fixed candidate pages and the realized local pools for Vuong's page cover. -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators
variable {V : Type*} {G : SimpleGraph V} {O A P S H R : Finset (Finset V)}
  {Q T U J : Finset V}

/-- Every two-blue source can be labelled by its red base and apex. -/
theorem source_coordinates (ht : G.IsNClique 3 Q) (hb : TwoBlue G O Q) :
    ∃ a b z, Q = {a,b,z} ∧ s(a,b) ∈ redPart G O Q := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (redPart G O Q).card from
    by rw [redPart_single ht hb]; decide)
  revert he
  refine Sym2.inductionOn e (fun a b he => ?_)
  obtain ⟨z,_,_,hQ⟩ := apex_of_edge ht (Finset.mem_sdiff.mp he).1
  exact ⟨a,b,z,hQ,he⟩

theorem FreePage.exists_apex {a b : V}
    (hf : FreePage G O A P Q U) (hr : s(a,b) ∈ redPart G O Q) :
    ∃ x, U = {a,b,x} := by
  have he : s(a,b) ∈ redPart G O U := hf.2.2.2.1.symm ▸ hr
  obtain ⟨x,_,_,hx⟩ := apex_of_edge hf.1 (Finset.mem_sdiff.mp he).1
  exact ⟨x,hx⟩

theorem singleSources_disjoint_repeated :
    Disjoint (singleSources G O A P) (repeatedSources G O A P) := by
  refine Finset.disjoint_left.mpr ?_
  intro Q hS hH
  obtain ⟨T,hT,hu⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨X,Y,hne,hX,hY⟩ := (Finset.mem_filter.mp hH).2
  exact hne ((hu X hX).trans (hu Y hY).symm)

/-- The choices are fixed before considering any missed triangle. The
endpoints can later be reoriented without changing a candidate page. -/
structure PagePlan (G : SimpleGraph V) (O A P S H : Finset (Finset V)) where
  a : Finset V → V
  b : Finset V → V
  z : Finset V → V
  opts : Finset V → Finset V
  hs : S ⊆ singleSources G O A P
  hh : H ⊆ repeatedSources G O A P
  form : ∀ Q ∈ S ∪ H, Q = {a Q,b Q,z Q}
  baseRed : ∀ Q ∈ S ∪ H, s(a Q,b Q) ∈ redPart G O Q
  free : ∀ Q ∈ S ∪ H, ∀ x ∈ opts Q, FreePage G O A P Q {a Q,b Q,x}
  single_card : ∀ Q ∈ S, (opts Q).card = 1
  repeated_card : ∀ Q ∈ H, (opts Q).card = 2

namespace PagePlan

theorem exists_plan (v₀ : V) (h : Optimal G O A P)
    (hS : S ⊆ singleSources G O A P) (hH : H ⊆ repeatedSources G O A P) :
    Nonempty (PagePlan G O A P S H) := by
  have hCoord : ∀ Q ∈ S ∪ H, ∃ a b z : V, Q = {a,b,z} ∧ s(a,b) ∈ redPart G O Q := by
    intro Q hQ
    have hSource : Q ∈ P.filter (TwoBlue G O) := (Finset.mem_union.mp hQ).elim
      (fun hQ => (Finset.mem_filter.mp (hS hQ)).1) (fun hQ => (Finset.mem_filter.mp (hH hQ)).1)
    obtain ⟨hp,hT⟩ := Finset.mem_filter.mp hSource
    exact source_coordinates (h.pack.1 _ hp) hT
  have hAll : ∀ Q : Finset V, ∃ a b z : V, Q ∈ S ∪ H →
      Q = {a,b,z} ∧ s(a,b) ∈ redPart G O Q := by
    intro Q
    by_cases hq : Q ∈ S ∪ H
    · obtain ⟨a,b,z,he,hr⟩ := hCoord Q hq
      exact ⟨a,b,z,fun _ => ⟨he,hr⟩⟩
    · exact ⟨v₀,v₀,v₀,fun h => (hq h).elim⟩
  choose a b z hC using hAll
  have hNo := singleSources_disjoint_repeated (G := G) (O := O) (A := A) (P := P)
  have hBoth : Disjoint S H := (hNo.mono_left hS).mono_right hH
  have hOpts : ∀ Q : Finset V, ∃ D : Finset V,
      (Q ∈ S ∪ H → ∀ x ∈ D, FreePage G O A P Q {a Q,b Q,x}) ∧
        (Q ∈ S → D.card = 1) ∧ (Q ∈ H → D.card = 2) := by
    intro Q
    by_cases hqS : Q ∈ S
    · obtain ⟨T,hT,_⟩ := (Finset.mem_filter.mp (hS hqS)).2
      obtain ⟨x,rfl⟩ := hT.exists_apex (hC Q (Finset.mem_union_left _ hqS)).2
      exact ⟨{x},fun _ y hy => Finset.mem_singleton.mp hy ▸ hT,fun _ => by simp,
        fun hqH => (Finset.disjoint_left.mp hBoth hqS hqH).elim⟩
    · by_cases hqH : Q ∈ H
      · obtain ⟨T,U,hne,ht,hu⟩ := (Finset.mem_filter.mp (hH hqH)).2
        obtain ⟨x,rfl⟩ := ht.exists_apex (hC Q (Finset.mem_union_right _ hqH)).2
        obtain ⟨y,rfl⟩ := hu.exists_apex (hC Q (Finset.mem_union_right _ hqH)).2
        have hxy : x ≠ y := fun h => hne (congrArg (fun u => ({a Q,b Q,u} : Finset V)) h)
        refine ⟨{x,y},?_,fun h => (hqS h).elim,fun _ => Finset.card_pair hxy⟩
        intro _ u hu'
        rcases Finset.mem_insert.mp hu' with rfl|hu'
        · exact ht
        · rwa [Finset.mem_singleton.mp hu']
      · exact ⟨∅,fun _ x hx => (Finset.not_mem_empty x hx).elim,
          fun h => (hqS h).elim, fun h => (hqH h).elim⟩
  choose D hD using hOpts
  exact ⟨a,b,z,D,hS,hH,fun Q hQ => (hC Q hQ).1,fun Q hQ => (hC Q hQ).2,
    fun Q hQ => (hD Q).1 hQ,fun Q hQ => (hD Q).2.1 hQ,fun Q hQ => (hD Q).2.2 hQ⟩

variable (F : PagePlan G O A P S H)

include F in theorem mem_source (hQ : Q ∈ S ∪ H) : Q ∈ P.filter (TwoBlue G O) :=
  (Finset.mem_union.mp hQ).elim (fun hQ => (Finset.mem_filter.mp (F.hs hQ)).1)
    (fun hQ => (Finset.mem_filter.mp (F.hh hQ)).1)

include F in theorem single_repeated_disjoint : Disjoint S H :=
  (singleSources_disjoint_repeated.mono_left F.hs).mono_right F.hh

def opp (Q : Finset V) : Finset (Sym2 V) :=
  ((F.opts Q).image (fun x => s(F.z Q,x))).filter (· ∈ G.edgeSet)

def oppositeEdges : Finset (Sym2 V) := S.biUnion F.opp

def core : Finset (Sym2 V) := pageCandidateCore G O A P S H F.oppositeEdges

def initialPatch : Finset (Finset V) :=
  H.filter (fun Q => ∃ e ∈ bluePart G O Q, e ∈ F.core)

def reciprocal (Q U : Finset V) : Prop :=
  Q ≠ U ∧ F.z Q = F.z U ∧ F.opts Q = {F.a U,F.b U} ∧ F.opts U = {F.a Q,F.b Q}

theorem reciprocal_symm (hr : F.reciprocal Q U) : F.reciprocal U Q :=
  ⟨hr.1.symm,hr.2.1.symm,hr.2.2.2,hr.2.2.1⟩

theorem reciprocal_irr : ¬ F.reciprocal Q Q := fun h => h.1 rfl

theorem reciprocal_unique (h : Optimal G O A P)
    (hU : U ∈ S ∪ H) (hT : T ∈ S ∪ H)
    (hrU : F.reciprocal Q U) (hrT : F.reciprocal Q T) : U = T := by
  by_contra hn
  have hEq : ({F.a U,F.b U} : Finset V) = {F.a T,F.b T} :=
    hrU.2.2.1.symm.trans hrT.2.2.1
  have hbase : s(F.a U,F.b U) ∈ triangleEdges G U := (Finset.mem_sdiff.mp (F.baseRed U hU)).1
  have hbase' : s(F.a U,F.b U) ∈ triangleEdges G T := by
    obtain ⟨hadj,_,_⟩ := mem_pair_edges.mp hbase
    have haB : F.a U ∈ ({F.a T,F.b T} : Finset V) := hEq ▸ (by simp)
    have hbB : F.b U ∈ ({F.a T,F.b T} : Finset V) := hEq ▸ (by simp)
    refine mem_pair_edges.mpr ⟨hadj,?_,?_⟩
    · have haT : F.a U ∈ ({F.a T,F.b T,F.z T} : Finset V) := by simp_all; tauto
      exact Eq.mpr (congrArg (fun t => F.a U ∈ t) (F.form T hT)) haT
    · have hbT : F.b U ∈ ({F.a T,F.b T,F.z T} : Finset V) := by simp_all; tauto
      exact Eq.mpr (congrArg (fun t => F.b U ∈ t) (F.form T hT)) hbT
  exact Finset.disjoint_left.mp (h.pack.edges_disjoint (Finset.mem_filter.mp (F.mem_source hU)).1
    (Finset.mem_filter.mp (F.mem_source hT)).1 hn) hbase hbase'

end PagePlan

#print axioms PagePlan.exists_plan
#print axioms PagePlan.reciprocal_unique
end Tuza

