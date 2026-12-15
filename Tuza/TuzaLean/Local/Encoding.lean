import TuzaLean.Barrier

/-!
# Labelled local packing witnesses

Small tables are checked using lists of natural labels. This module proves
that the checks lift to genuine packings of a graph along an injective
map of their labels, including cardinalities and forbidden edges.
-/

noncomputable section
namespace Tuza.Local
open scoped Classical

abbrev Edge := ℕ × ℕ
abbrev Face := ℕ × ℕ × ℕ
abbrev Faces := List Face
abbrev Sides := List Edge

def side (a b : ℕ) : Edge := (min a b,max a b)

theorem side_comm (a b : ℕ) : side a b = side b a := by
  simp only [side,min_comm a b,max_comm a b]

def sides (T : Face) : Sides :=
  [side T.1 T.2.1,side T.1 T.2.2,side T.2.1 T.2.2]

def support (P : Faces) : Sides := P.flatMap sides

/-- Use the endpoint ordering to have just one code for each edge. -/
abbrev Standard (n : ℕ) (E : Sides) := ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n

abbrev Inside (X Y : Sides) := ∀ e ∈ X, e ∈ Y
abbrev Outside (X Y : Sides) := ∀ e ∈ X, e ∉ Y

abbrev ValidPack (d : ℕ) (X Y : Sides) (P : Faces) :=
  P.length = d ∧ (support P).Nodup ∧ Inside (support P) X ∧ Outside (support P) Y

variable {V : Type*} {G : SimpleGraph V} {a b c x y z : V}
  {n d i j : ℕ} {f : ℕ → V} {g : V → ℕ}
  {e e' : Edge} {D E X Y : Sides} {P : Faces}

/-- A label map and a left inverse, required only on the finite support. -/
def Labels (n : ℕ) (f : ℕ → V) (g : V → ℕ) : Prop := ∀ i < n, g (f i) = i

def evalE (f : ℕ → V) (e : Edge) : Sym2 V := s(f e.1,f e.2)
def evalL (f : ℕ → V) (E : Sides) : Finset (Sym2 V) := (E.map (evalE f)).toFinset
def evalT (f : ℕ → V) (T : Face) : Finset V := {f T.1, f T.2.1, f T.2.2}
def evalP (f : ℕ → V) (P : Faces) : Finset (Finset V) := (P.map (evalT f)).toFinset

theorem eval_side (f : ℕ → V) (i j : ℕ) : evalE f (side i j) = s(f i,f j) := by
  unfold evalE side
  rcases le_total i j with h|h
  · simp [min_eq_left h,max_eq_right h]
  simp [min_eq_right h,max_eq_left h,Sym2.eq_swap (a := f j) (b := f i)]

@[simp] theorem evalL_nil : evalL f [] = ∅ := by simp [evalL]
@[simp] theorem evalL_cons : evalL f (e :: E) = insert (evalE f e) (evalL f E) :=
  List.toFinset_cons
@[simp] theorem evalL_append : evalL f (X ++ Y) = evalL f X ∪ evalL f Y := by
  ext
  simp [evalL]

theorem mem_evalL {s : Sym2 V} : s ∈ evalL f E ↔ ∃ e ∈ E, evalE f e = s := by
  simp only [evalL,List.mem_toFinset,List.mem_map]

theorem evalL_mono (h : Inside X Y) : evalL f X ⊆ evalL f Y := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_evalL.mp he
  exact mem_evalL.mpr ⟨p,h p hp,rfl⟩

theorem card_evalL : (evalL f E).card ≤ E.length := by
  simpa only [List.length_map] using List.toFinset_card_le (E.map (evalE f))

theorem Labels.decode (h : Labels n f g) (hs : Standard n E)
    (he : s(a,b) ∈ evalL f E) :
    g a < n ∧ g b < n ∧ f (g a) = a ∧ f (g b) = b ∧ side (g a) (g b) ∈ E := by
  obtain ⟨⟨u,v⟩,hu,he⟩ := mem_evalL.mp he
  obtain ⟨huv,hv⟩ : u < v ∧ v < n := hs _ hu
  have hu' := lt_trans huv hv
  change s(f u,f v) = s(a,b) at he
  have hop : side u v = (u,v) := by simp [side,min_eq_left huv.le,max_eq_right huv.le]
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h _ hu',h _ hv,hop]
    exact ⟨hu',hv,rfl,rfl,hu⟩
  rw [h _ hv,h _ hu',side_comm,hop]
  exact ⟨hv,hu',rfl,rfl,hu⟩

theorem Labels.inj (h : Labels n f g) (hi : i < n) (hj : j < n) (he : f i = f j) : i = j := by
  rw [← h i hi,← h j hj,he]

theorem Labels.edge_inj (h : Labels n f g) (hs : Standard n E)
    (he : e ∈ E) (he' : e' ∈ E) (heq : evalE f e = evalE f e') : e = e' := by
  obtain ⟨hi,hj⟩ := hs e he
  obtain ⟨hi',hj'⟩ := hs e' he'
  rcases Sym2.eq_iff.mp heq with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Prod.ext (h.inj (hi.trans hj) (hi'.trans hj') ha) (h.inj hj hj' hb)
  have := h.inj (hi.trans hj) hj' ha
  have := h.inj hj (hi'.trans hj') hb
  omega

theorem Labels.eval_disjoint (h : Labels n f g) (hs : Standard n (X ++ Y))
    (hd : Outside X Y) : Disjoint (evalL f X) (evalL f Y) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨a,ha,rfl⟩ := mem_evalL.mp he
  obtain ⟨b,hb,heq⟩ := mem_evalL.mp hf
  have := h.edge_inj hs (List.mem_append.mpr (Or.inr hb))
    (List.mem_append.mpr (Or.inl ha)) heq
  subst b
  exact hd a ha hb

theorem std_subset (h : Standard n E) (hs : Inside X E) : Standard n X :=
  fun e he => h e (hs e he)

theorem std_append (h : Standard n X) (hs : Standard n Y) : Standard n (X ++ Y) := by
  intro e he
  exact (List.mem_append.mp he).elim (h e) (hs e)

theorem std_side (h₁ : i < n) (h₂ : j < n) (hn : i ≠ j) :
    (side i j).1 < (side i j).2 ∧ (side i j).2 < n := by
  simp only [side]; omega

/-- All three edge codes of an embedded valid face and no others. -/
theorem triangleEdges_triple (ha : G.Adj a b) (hb : G.Adj a c) (hc : G.Adj b c) :
    triangleEdges G {a,b,c} = {s(a,b),s(a,c),s(b,c)} := by
  ext e
  constructor
  · refine Sym2.inductionOn e (fun v w he => ?_)
    obtain ⟨hadj,hv,hw⟩ := mem_pair_edges.mp he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
      first | exact False.elim (hadj.ne rfl) | simp [Sym2.eq_iff]
  intro he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [mem_pair_edges,ha,hb,hc]

theorem face_of_edges {T : Face}
    (hg : ∀ e ∈ evalL f (sides T), e ∈ G.edgeSet) :
    G.IsNClique 3 (evalT f T) ∧ triangleEdges G (evalT f T) = evalL f (sides T) := by
  obtain ⟨a,b,c⟩ := T
  simp only [sides,evalL_cons,evalL_nil,eval_side] at *
  have ha : G.Adj (f a) (f b) := G.mem_edgeSet.mp (hg _ (by simp))
  have hb : G.Adj (f a) (f c) := G.mem_edgeSet.mp (hg _ (by simp))
  have hc : G.Adj (f b) (f c) := G.mem_edgeSet.mp (hg _ (by simp))
  exact ⟨SimpleGraph.is3Clique_iff.mpr ⟨_,_,_,ha,hb,hc,rfl⟩,triangleEdges_triple ha hb hc⟩

theorem eval_pack (h : Labels n f g) (hs : Standard n (support P))
    (hd : (support P).Nodup) (hg : ∀ e ∈ evalL f (support P), e ∈ G.edgeSet) :
    Packing G (evalP f P) ∧ (evalP f P).card = P.length ∧
      edges G (evalP f P) = evalL f (support P) := by
  induction P with
  | nil =>
    simp only [evalP,List.map_nil,List.toFinset_nil,support,List.flatMap_nil,
      evalL_nil,edges_empty,List.length_nil,Finset.card_empty,and_true]
    exact Packing.empty G
  | cons T P ih =>
    have hsup : support (T::P) = sides T ++ support P := List.flatMap_cons
    rw [hsup] at hs hd hg ⊢
    rw [evalL_append] at hg ⊢
    obtain ⟨_,hdp,hdis⟩ := List.nodup_append.mp hd
    obtain ⟨ht,hte⟩ := face_of_edges (f := f) (T := T)
      (fun e he => hg _ (Finset.mem_union_left _ he))
    obtain ⟨hp,hpc,hpe⟩ := ih
      (std_subset hs (fun _ he => List.mem_append.mpr (Or.inr he))) hdp
      (fun _ he => hg _ (Finset.mem_union_right _ he))
    have hno : Disjoint (edges G {evalT f T}) (edges G (evalP f P)) := by
      rw [edges_singleton,hte,hpe]
      exact h.eval_disjoint hs (fun _ he => List.disjoint_left.mp hdis he)
    have heq : evalP f (T::P) = {evalT f T} ∪ evalP f P := by
      ext; simp [evalP]
    rw [heq,Finset.card_union_of_disjoint ((Packing.single ht).disjoint_of_edges hno),
      Finset.card_singleton,hpc,List.length_cons,Nat.add_comm 1,edges_union,edges_singleton,hte,hpe]
    exact ⟨(Packing.single ht).union hp hno,rfl,rfl⟩

theorem lift_pack (h : Labels n f g) (hs : Standard n D) (hy : Standard n Y)
    (hg : ∀ e ∈ evalL f D, e ∈ G.edgeSet) (hv : ValidPack d D Y P) :
    Fits G (evalL f D) d (evalP f P) ∧ Disjoint (edges G (evalP f P)) (evalL f Y) := by
  obtain ⟨hc,hn,hsub,hno⟩ := hv
  have hst := std_subset hs hsub
  obtain ⟨hp,hpc,hpe⟩ := eval_pack h hst hn (fun _ he => hg _ (evalL_mono hsub he))
  rw [hpe]
  exact ⟨⟨hp,hpc.trans hc,by rw [hpe]; exact evalL_mono hsub⟩,
    h.eval_disjoint (std_append hst hy) hno⟩

#print axioms eval_pack
#print axioms lift_pack

end Tuza.Local
