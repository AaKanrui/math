import TuzaLean.RootCounts

/-!
# Global lexicographic choice of root, page and residual packings
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T : Finset V}
  {O A P O' A' P' Q : Finset (Finset V)} {k : ℕ}

/-- Optimize first the number of roots, then of outer pages, then of
one-red residual triangles, then the full residual packing size.
The maxima compare different root packings, not just one fixed O. -/
structure Optimal (G : SimpleGraph V) (O A P : Finset (Finset V)) : Prop where
  outer : Outer G O A
  pack : Packing G P
  avoid : Disjoint (edges G A) (edges G P)
  outerMax : ∀ ⦃O' A'⦄, Outer G O' A' → A'.card ≤ A.card
  sourceMax : ∀ ⦃O' A' P'⦄, Outer G O' A' → A'.card = A.card →
    Packing G P' → Disjoint (edges G A') (edges G P') →
    (P'.filter (TwoBlue G O')).card ≤ (P.filter (TwoBlue G O)).card
  extensionMax : ∀ ⦃O' A' P'⦄, Outer G O' A' → A'.card = A.card →
    Packing G P' → Disjoint (edges G A') (edges G P') →
    (P'.filter (TwoBlue G O')).card = (P.filter (TwoBlue G O)).card →
    P'.card ≤ P.card


/-- A bounded natural-valued coordinate attains its optimum. -/
private theorem greatest_coordinate (f : ℕ → Prop) (n : ℕ)
    (hw : ∃ i, f i) (hb : ∀ i, f i → i ≤ n) :
    ∃ i, f i ∧ ∀ j, f j → j ≤ i := by
  obtain ⟨i,hi⟩ := hw
  exact ⟨Nat.findGreatest f n,Nat.findGreatest_spec (hb _ hi) hi,
    fun j hj => Nat.le_findGreatest (hb _ hj) hj⟩

theorem optimal_exists (hk : PackingNumber G k) :
    ∃ O A P, Optimal G O A P ∧ O.card = k := by
  obtain ⟨R,hR,hr⟩ := hk.1
  have h0 : Outer G R ∅ :=
    ⟨hR,(fun _ h => hr ▸ hk.2 _ h),Packing.empty G,by simp⟩
  let f := fun a : ℕ => ∃ O A, Outer G O A ∧ A.card = a
  have hb : ∀ a, f a → a ≤ k := by
    rintro _ ⟨O,A,h,rfl⟩
    exact hk.2 A h.pages
  obtain ⟨a,⟨O₀,A₀,h₀,ha₀⟩,hmax⟩ := greatest_coordinate f k ⟨_,R,∅,h0,rfl⟩ hb
  let g := fun p : ℕ => ∃ O A P, Outer G O A ∧ A.card = a ∧ Packing G P ∧
    Disjoint (edges G A) (edges G P) ∧ (P.filter (TwoBlue G O)).card = p
  have hb' : ∀ p, g p → p ≤ k := by
    rintro _ ⟨O,A,P,_,_,hp,_,rfl⟩
    exact (Finset.card_filter_le _ _).trans (hk.2 P hp)
  have hg : ∃ p, g p := ⟨_,O₀,A₀,∅,h₀,ha₀,Packing.empty G,by simp,rfl⟩
  obtain ⟨p,⟨O₁,A₁,P₁,h₁,ha₁,hP₁,hd₁,hs₁⟩,hmax'⟩ := greatest_coordinate g k hg hb'
  let q := fun m : ℕ => ∃ O A P, Outer G O A ∧ A.card = a ∧ Packing G P ∧
    Disjoint (edges G A) (edges G P) ∧ (P.filter (TwoBlue G O)).card = p ∧ P.card = m
  have hb'' : ∀ m, q m → m ≤ k := by
    rintro _ ⟨O,A,P,_,_,hp,_,_,rfl⟩
    exact hk.2 P hp
  have hq : ∃ m, q m := ⟨_,O₁,A₁,P₁,h₁,ha₁,hP₁,hd₁,hs₁,rfl⟩
  obtain ⟨m,⟨O,A,P,h,ha,hP,hd,hs,hc⟩,hmax''⟩ := greatest_coordinate q k hq hb''
  refine ⟨O,A,P,⟨h,hP,hd,?_,?_,?_⟩,le_antisymm (hk.2 _ h.roots) (hr ▸ h.max _ hR)⟩
  · intro O' A' h'
    rw [ha]
    exact hmax _ ⟨O',A',h',rfl⟩
  · intro O' A' P' h' ha' hp' hd'
    rw [hs]
    exact hmax' _ ⟨O',A',P',h',ha'.trans ha,hp',hd',rfl⟩
  · intro O' A' P' h' ha' hp' hd' hs'
    rw [hc]
    exact hmax'' _ ⟨O',A',P',h',ha'.trans ha,hp',hd',hs'.trans hs,rfl⟩

theorem Optimal.bound_sources (h : Optimal G O A P) (h' : Outer G O' A')
    (ha : A'.card = A.card) (hq : Packing G Q) (hd : Disjoint (edges G A') (edges G Q))
    (hblue : ∀ T ∈ Q, TwoBlue G O' T) :
    Q.card ≤ (P.filter (TwoBlue G O)).card := by
  have he := h.sourceMax h' ha hq hd
  rwa [Finset.filter_eq_self.mpr hblue] at he

theorem Optimal.rebuild (h : Optimal G O A P) (h' : Outer G O' A')
    (ha : A'.card = A.card) (hp : Packing G P') (hd : Disjoint (edges G A') (edges G P'))
    (hs : (P'.filter (TwoBlue G O')).card = (P.filter (TwoBlue G O)).card)
    (hc : P'.card = P.card) : Optimal G O' A' P' := by
  refine ⟨h',hp,hd,?_,?_,?_⟩
  · intro R S ht
    rw [ha]
    exact h.outerMax ht
  · intro R S B ht he hu hv
    rw [hs]
    exact h.sourceMax ht (he.trans ha) hu hv
  · intro R S B ht he hu hv hf
    rw [hc]
    exact h.extensionMax ht (he.trans ha) hu hv (hf.trans hs)

theorem Optimal.combined (h : Optimal G O A P) : Packing G (A ∪ P) :=
  h.outer.pages.union h.pack h.avoid

theorem Optimal.parameters (h : Optimal G O A P) :
    (A ∪ P).card = A.card + P.card ∧ A.card + P.card ≤ O.card := by
  have hc := Finset.card_union_of_disjoint (h.outer.pages.disjoint_of_edges h.avoid)
  exact ⟨hc,hc ▸ h.outer.max _ h.combined⟩

theorem Optimal.number (h : Optimal G O A P) : PackingNumber G O.card :=
  ⟨⟨_,h.outer.roots,rfl⟩,h.outer.max⟩

theorem Optimal.hits_triangle (h : Optimal G O A P) (ht : G.IsNClique 3 T) :
    ¬ Disjoint (triangleEdges G T) (edges G (A ∪ P)) := by
  intro hd
  rw [edges_union,Finset.disjoint_union_right] at hd
  have hp : Disjoint (edges G P) (edges G {T}) := by simpa using hd.2.symm
  have he : Disjoint (edges G A) (edges G (P ∪ {T})) := by
    rw [edges_union,edges_singleton,Finset.disjoint_union_right]
    exact ⟨h.avoid,hd.1.symm⟩
  have hs := h.pack.union (Packing.single ht) hp
  have hle := h.sourceMax h.outer rfl hs he
  have hge := Finset.card_le_card (Finset.filter_subset_filter (TwoBlue G O)
    (show P ⊆ P ∪ {T} from Finset.subset_union_left))
  have hc := h.extensionMax h.outer rfl hs he (le_antisymm hle hge)
  rw [Finset.card_union_of_disjoint (h.pack.disjoint_of_edges hp),Finset.card_singleton] at hc
  omega

theorem Optimal.hits (h : Optimal G O A P) :
    ∀ T ∈ O, ¬ Disjoint (triangleEdges G T) (edges G (A ∪ P)) :=
  fun _ ht => h.hits_triangle (h.outer.roots.1 _ ht)

theorem Outer.no_all_red (h : Outer G O A) (ht : G.IsNClique 3 T) :
    0 < (triangleEdges G T ∩ edges G O).card := by
  by_contra! he
  have hd : Disjoint (edges G O) (edges G {T}) := by
    rw [edges_singleton,disjoint_comm,Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  have hc := h.max _ (h.roots.union (Packing.single ht) hd)
  rw [Finset.card_union_of_disjoint (h.roots.disjoint_of_edges hd),Finset.card_singleton] at hc
  omega

theorem Optimal.residual (h : Optimal G O A P) (ht : G.IsNClique 3 T)
    (ha : Disjoint (edges G A) (triangleEdges G T)) :
    TwoBlue G O T ∨ ThreeBlue G O T := by
  have hlow := h.outer.no_all_red ht
  have hhigh := (Finset.card_le_card (Finset.inter_subset_left
    (s₁ := triangleEdges G T) (s₂ := edges G O))).trans (triangleEdges_card_le_three ht)
  have hn : ¬ OneBlue G O T := by
    intro hb
    have hd : Disjoint (edges G A) (edges G {T}) := by simpa using ha
    have h' : Outer G O (A ∪ {T}) := by
      refine ⟨h.outer.roots,h.outer.max,h.outer.pages.union (Packing.single ht) hd,?_⟩
      intro S hs
      rcases Finset.mem_union.mp hs with hs|hs
      · exact h.outer.blue _ hs
      · rw [Finset.mem_singleton.mp hs]
        exact hb
    have hc := h.outerMax h'
    rw [Finset.card_union_of_disjoint (h.outer.pages.disjoint_of_edges hd),Finset.card_singleton] at hc
    omega
  unfold OneBlue at hn
  unfold TwoBlue ThreeBlue
  omega

theorem Optimal.classification (h : Optimal G O A P) :
    ∀ T ∈ P, TwoBlue G O T ∨ ThreeBlue G O T := by
  intro T ht
  apply h.residual (h.pack.1 _ ht)
  exact Finset.disjoint_left.mpr fun _ he hf =>
    Finset.disjoint_left.mp h.avoid he (mem_edges.mpr ⟨T,ht,hf⟩)

theorem Optimal.occupied_identity (h : Optimal G O A P) :
    2 * O.card + (O.filter (ThreeBlue G (A ∪ P))).card + 2 * A.card +
      (P.filter (TwoBlue G O)).card =
      3 * (A ∪ P).card + (O.filter (OneBlue G (A ∪ P))).card :=
  h.outer.occupied_identity h.pack h.avoid h.classification h.hits

theorem Optimal.marked_slack {ι : Type*} {F : ι → Marked.Mark V} {I : Finset ι} {tau : ℕ}
    (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hv : ∀ i ∈ I, Marked.Private G O (A ∪ P) (F i))
    (ho : Set.InjOn (fun i => (F i).owner) I)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i).sides (F j).sides) :
    tau + 2 * A.card + (P.filter (TwoBlue G O)).card +
      (I.image (fun i => (F i).hinge)).card + (O.filter (ThreeBlue G (A ∪ P))).card ≤
      4 * O.card + 6 * (O.card - (A ∪ P).card) :=
  h.outer.marked_slack h.number ht h.pack h.avoid h.classification h.hits hv ho hs

#print axioms Tuza.optimal_exists
#print axioms Tuza.Optimal.classification
#print axioms Tuza.Optimal.hits
#print axioms Tuza.Optimal.marked_slack

end Tuza
