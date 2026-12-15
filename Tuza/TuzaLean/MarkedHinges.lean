import TuzaLean.MarkedCover

/-!
# From private hinges to the marked-packing bound

One mark for each root with exactly one occupied edge; one mark for
each distinct hinge, not for each page. No independence between the
two sets of marks is assumed.
-/

noncomputable section
namespace Tuza.Marked
open scoped Classical BigOperators

variable {V ι : Type*} {G : SimpleGraph V} {T : Finset V}
  {O K : Finset (Finset V)} {F : ι → Mark V} {I : Finset ι}
  {m n : Mark V} {e : Sym2 V} {k tau : ℕ}

/-- Recover the owner, spine and apices from one occupied edge. -/
theorem mark_of_one (hp : Packing G K) (hT : G.IsNClique 3 T) (h : OneBlue G K T) :
    ∃ m : Mark V, Valid G K m ∧ m.tet = false ∧ m.body G = triangleEdges G T := by
  obtain ⟨a,b,he⟩ := Sym2.exists.mp (Finset.card_eq_one.mp h)
  have hs : s(a,b) ∈ triangleEdges G T ∩ edges G K := by simp [he]
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hs
  obtain ⟨U,hu,he'⟩ := mem_edges.mp hb
  obtain ⟨z,_,_,rfl⟩ := apex_of_edge (hp.1 _ hu) he'
  obtain ⟨x,_,_,rfl⟩ := apex_of_edge hT ha
  have hz : z ≠ x := by rintro rfl; exact h.ne_root hp hu
  let m : Mark V := ⟨a,b,z,x,false⟩
  have hm : m.body G = triangleEdges G {a,b,x} := by
    simp [m,Mark.body,Mark.page,Mark.vertices]
  refine ⟨m, ⟨hu,hT,hz,by simp [m],?_⟩,rfl,hm⟩
  intro e h₁ h₂
  rw [hm] at h₁
  have hmem := Finset.mem_inter.mpr ⟨h₁,h₂⟩
  rw [he,Finset.mem_singleton] at hmem
  rw [hmem]
  exact he'

def Mark.sides (m : Mark V) : Finset (Sym2 V) := {s(m.a,m.x),s(m.b,m.x)}
def Mark.hinge (m : Mark V) := s(m.z,m.x)

/-- Geometry required of a private source. The blue gates at the
source are not needed for the marked-packing estimate. -/
structure Private (G : SimpleGraph V) (O K : Finset (Finset V)) (m : Mark V) : Prop where
  isTet : m.tet = true
  source : m.owner ∈ K
  page : G.IsNClique 3 m.page
  redBase : s(m.a,m.b) ∉ edges G O
  blue : m.sides ⊆ edges G O
  free : Disjoint m.sides (edges G K)
  adjacent : G.Adj m.z m.x
  redHinge : m.hinge ∉ edges G O
  unselected : m.hinge ∉ edges G K

theorem Mark.petal {y : V} (hy : y ∈ m.owner) : s(y,m.x) ∈ m.sides ∨ s(y,m.x) = m.hinge := by
  simp only [Mark.owner,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl <;> simp [Mark.sides,Mark.hinge]

theorem Mark.body_split (ht : m.tet = true) (he : e ∈ m.body G) :
    e ∈ triangleEdges G m.owner ∨ e ∈ m.sides ∨ e = m.hinge := by
  revert he
  refine Sym2.inductionOn e (fun a b he => ?_)
  obtain ⟨hab,ha,hb⟩ := mem_pair_edges.mp he
  have hc (y) (hy : y ∈ m.vertices) : y ∈ m.owner ∨ y = m.x := by
    simp [Mark.vertices,ht,Mark.page,Mark.owner] at hy ⊢
    tauto
  rcases hc a ha with ho|rfl
  · rcases hc b hb with hn|rfl
    · exact Or.inl (mem_pair_edges.mpr ⟨hab,ho,hn⟩)
    · exact Or.inr (Mark.petal ho)
  rcases hc b hb with hn|rfl
  · rw [Sym2.eq_swap]
    exact Or.inr (Mark.petal hn)
  · exact (hab.ne rfl).elim

theorem Private.valid (h : Private G O K m) : Valid G K m := by
  refine ⟨h.source,h.page,h.adjacent.ne,fun _ => h.adjacent,?_⟩
  intro e he hk
  rcases Mark.body_split h.isTet he with he|he|he
  · exact he
  · exact (Finset.disjoint_left.mp h.free he hk).elim
  · exact (h.unselected (he ▸ hk)).elim

theorem Private.red (h : Private G O K m) : Disjoint (edges G O) m.pair := by
  refine Finset.disjoint_right.mpr ?_
  intro e he
  rcases Finset.mem_insert.mp he with he|he
  · rw [he]; exact h.redBase
  · rw [Finset.mem_singleton.mp he]; exact h.redHinge

theorem Private.disjoint (h : Private G O K m) (h' : Private G O K n)
    (hp : Packing G K) (ho : m.owner ≠ n.owner)
    (hs : Disjoint m.sides n.sides) (hh : m.hinge ≠ n.hinge) :
    Disjoint (m.body G) (n.body G) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  rcases Mark.body_split h.isTet he with het|he'|he'
  · exact Finset.disjoint_left.mp (h'.valid.avoid hp h.source ho.symm) hf het
  · rcases Mark.body_split h'.isTet hf with hft|hf'|hf'
    · exact Finset.disjoint_left.mp (h.valid.avoid hp h'.source ho) he hft
    · exact Finset.disjoint_left.mp hs he' hf'
    · exact h'.redHinge (hf' ▸ h.blue he')
  rcases Mark.body_split h'.isTet hf with hft|hf'|hf'
  · exact Finset.disjoint_left.mp (h.valid.avoid hp h'.source ho) he hft
  · exact h.redHinge (he' ▸ h'.blue hf')
  · exact hh (he'.symm.trans hf')

/-- Combining all one-edge roots with a family of tetrahedral marks. -/
theorem tetra_bound [Fintype ι] (hk : PackingNumber G k) (ht : CoverNumber G tau)
    (hO : Packing G O) (hK : Packing G K) (hv : ∀ i, Valid G K (F i))
    (htet : ∀ i, (F i).tet = true)
    (hred : ∀ i, Disjoint (edges G O) (F i).pair)
    (hsep : ∀ i j, i ≠ j → Disjoint ((F i).body G) ((F j).body G)) :
    tau + 9 * K.card + ((O.filter (OneBlue G K)).card + Fintype.card ι) ≤ 12 * k := by
  let M := O.filter (OneBlue G K)
  have hroot (T : M) : T.val ∈ O := (Finset.mem_filter.mp T.property).1
  have hmark (T : M) := mark_of_one hK (hO.1 _ (hroot T)) (Finset.mem_filter.mp T.property).2
  choose g hg hg' hb using hmark
  let f : M ⊕ ι → Mark V := Sum.elim g F
  have hd : Family G K f Finset.univ := by
    refine ⟨hK,?_,?_,?_⟩
    · rintro (T|i) _
      · exact hg T
      · exact hv i
    · rintro (T|i) _ (U|j) _ hn heq
      · change Disjoint ((g T).body G) ((g U).body G)
        rw [hb,hb]
        exact hO.edges_disjoint (hroot T) (hroot U)
          (fun he => hn (congrArg Sum.inl (Subtype.ext he)))
      · change (g T).tet = (F j).tet at heq
        simp [hg',(htet j)] at heq
      · change (F i).tet = (g U).tet at heq
        simp [hg',(htet i)] at heq
      · have hne : i ≠ j := by rintro rfl; contradiction
        exact hsep i j hne
    · rintro (T|i) _ (U|j) _ h₁ h₂
      · exact (Bool.false_ne_true ((hg' U).symm.trans h₂)).elim
      · change Disjoint ((g T).body G) (F j).pair
        rw [hb]
        exact Finset.disjoint_left.mpr fun _ he hf =>
          Finset.disjoint_left.mp (hred j) (mem_edges.mpr ⟨_,hroot T,he⟩) hf
      · exact (Bool.false_ne_true (h₁.symm.trans (htet i))).elim
      · exact (Bool.false_ne_true (h₁.symm.trans (htet i))).elim
  have he := hd.bound hk ht
  rw [Finset.card_univ, Fintype.card_sum,Fintype.card_coe] at he
  exact he

/-- Marking distinct private hinges. The index set can be empty. -/
theorem private_bound [Fintype ι] (hk : PackingNumber G k) (ht : CoverNumber G tau)
    (hO : Packing G O) (hK : Packing G K) (h : ∀ i, Private G O K (F i))
    (ho : Function.Injective (fun i => (F i).owner))
    (hs : ∀ i j, i ≠ j → Disjoint (F i).sides (F j).sides)
    (hh : Function.Injective (fun i => (F i).hinge)) :
    tau + 9 * K.card + ((O.filter (OneBlue G K)).card + Fintype.card ι) ≤ 12 * k := by
  exact tetra_bound (F := F) hk ht hO hK (fun i => (h i).valid)
    (fun i => (h i).isTet) (fun i => (h i).red)
    (fun i j hne => (h i).disjoint (h j) hK (fun ha => hne (ho ha)) (hs i j hne)
      (fun ha => hne (hh ha)))

/-- Select one witness per distinct hinge. No assumption on how often
a hinge appeared before choosing representatives is needed. -/
theorem hinge_bound (hk : PackingNumber G k) (ht : CoverNumber G tau)
    (hO : Packing G O) (hK : Packing G K) (h : ∀ i ∈ I, Private G O K (F i))
    (ho : Set.InjOn (fun i => (F i).owner) I)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i).sides (F j).sides) :
    tau + 9 * K.card + (O.filter (OneBlue G K)).card +
      (I.image (fun i => (F i).hinge)).card ≤ 12 * k := by
  let H := I.image (fun i => (F i).hinge)
  have hw (e : H) : ∃ i ∈ I, (F i).hinge = e.val := Finset.mem_image.mp e.property
  choose w hw he using hw
  have hh : Function.Injective (fun e => (F (w e)).hinge) := by
    intro b c heq
    apply Subtype.ext
    exact (he b).symm.trans (heq.trans (he c))
  have hinj : Function.Injective w := fun _ _ heq => hh (congrArg (fun i => (F i).hinge) heq)
  have hv := private_bound (F := fun e => F (w e)) hk ht hO hK
    (fun e => h _ (hw e)) (fun b c hb => hinj (ho (hw b) (hw c) hb))
    (fun b c hn => hs _ (hw b) _ (hw c) (fun heq => hn (hinj heq))) hh
  rw [Fintype.card_coe,← Nat.add_assoc] at hv
  exact hv

#print axioms Tuza.Marked.hinge_bound
end Tuza.Marked
