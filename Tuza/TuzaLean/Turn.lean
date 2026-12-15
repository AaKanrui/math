import TuzaLean.BoundaryTag
import TuzaLean.PrivateFaces

/-!
# Turning a pair of pages onto the opposite edge

A present diagonal outside all old supports completes a four-clique.
Rotating onto that diagonal keeps the first two packing sizes, and each
new edge outside the old supports must be the diagonal itself. This last
point allows a second rotation in a distinct representative region.
-/

noncomputable section
namespace Tuza.Coloring
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {R J S L X Y W : Finset V}
    {O A P : Finset (Finset V)} {e f d d' : Sym2 V} {a b x z : V}

structure Spine (G : SimpleGraph V) (O A : Finset (Finset V)) (R J : Finset V)
    (e : Sym2 V) : Prop where
  root : R ∈ O
  page : J ∈ A
  onRoot : e ∈ triangleEdges G R
  onPage : e ∈ triangleEdges G J

theorem Spine.meet (h : Spine G O A R J e) : Meet G R J :=
  meet_iff.mpr ⟨e,h.onRoot,h.onPage⟩

theorem Spine.blue (h : Spine G O A R J e) : e ∈ edges G O :=
  mem_edges.mpr ⟨R,h.root,h.onRoot⟩

theorem Spine.paged (h : Spine G O A R J e) : e ∈ edges G A :=
  mem_edges.mpr ⟨J,h.page,h.onPage⟩

theorem Spine.unique (h : Spine G O A R J e) (ho : Outer G O A)
    (hs : Spine G O A S L f) (hr : R = S) : e = f := by
  subst S
  have heq := ho.page_unique h.root h.page hs.page h.meet hs.meet
  subst L
  exact card_le_one.mp (ho.blue J h.page).le _ (mem_inter.mpr ⟨h.onPage,h.blue⟩)
    _ (mem_inter.mpr ⟨hs.onPage,hs.blue⟩)

/-- A diagonal completing a pair of pages. -/
structure Rep (G : SimpleGraph V) (O A : Finset (Finset V)) (R J : Finset V)
    (e d : Sym2 V) : Prop extends Spine G O A R J e where
  newEdge : d ∈ triangleEdges G (R ∪ J)
  freshO : d ∉ edges G O
  freshA : d ∉ edges G A

theorem unique_extra (hd : d ∈ triangleEdges G (({a,b,z} : Finset V) ∪ {a,b,x}))
    (hz : d ∉ triangleEdges G {a,b,z}) (hx : d ∉ triangleEdges G {a,b,x}) :
    d = s(z,x) := by
  revert hd hz hx
  refine Sym2.inductionOn d fun v w hd hz hx => ?_
  obtain ⟨h,v',w'⟩ := mem_pair_edges.mp hd
  have h1 : v ∉ ({a,b,z} : Finset V) ∨ w ∉ ({a,b,z} : Finset V) :=
    not_and_or.mp (fun hvw => hz (mem_pair_edges.mpr ⟨h,hvw⟩))
  have h2 : v ∉ ({a,b,x} : Finset V) ∨ w ∉ ({a,b,x} : Finset V) :=
    not_and_or.mp (fun hvw => hx (mem_pair_edges.mpr ⟨h,hvw⟩))
  have only_one {u y t : V} (hu : u ∈ ({a,b,y} : Finset V)) (hn : u ∉ ({a,b,t} : Finset V)) :
      u = y := by
    rcases mem_insert.mp hu with rfl|hu
    · exact (hn (by simp)).elim
    rcases mem_insert.mp hu with rfl|hu
    · exact (hn (by simp)).elim
    exact mem_singleton.mp hu
  have hv := mem_union.mp v'
  have hw := mem_union.mp w'
  rw [Sym2.eq_iff]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact (h2 (hv.resolve_left h1)).elim
  · exact Or.inr ⟨only_one (hv.resolve_left h1) h1,only_one (hw.resolve_right h2) h2⟩
  · exact Or.inl ⟨only_one (hv.resolve_right h2) h2,only_one (hw.resolve_left h1) h1⟩
  · exact (h2 (hw.resolve_left h1)).elim

theorem Rep.closure (h : Rep G O A R J e d) (ho : Outer G O A)
    (hf : f ∈ triangleEdges G (R ∪ J)) :
    f = d ∨ f ∈ triangleEdges G R ∨ f ∈ triangleEdges G J := by
  by_cases hr : f ∈ triangleEdges G R
  · exact Or.inr (Or.inl hr)
  by_cases hj : f ∈ triangleEdges G J
  · exact Or.inr (Or.inr hj)
  have h₁ : d ∉ triangleEdges G R := fun he => h.freshO (mem_edges.mpr ⟨R,h.root,he⟩)
  have h₂ : d ∉ triangleEdges G J := fun he => h.freshA (mem_edges.mpr ⟨J,h.page,he⟩)
  have hd := h.newEdge
  obtain ⟨w,hw,hw'⟩ := meet_iff.mp h.toSpine.meet
  have hR := ho.roots.1 _ h.root
  have hJ := ho.pages.1 _ h.page
  clear h
  revert hw hw'
  refine Sym2.inductionOn w fun a b hw hw' => ?_
  obtain ⟨z,_,_,rfl⟩ := apex_of_edge hR hw
  obtain ⟨x,_,_,rfl⟩ := apex_of_edge hJ hw'
  exact Or.inl ((unique_extra hf hr hj).trans (unique_extra hd h₁ h₂).symm)

theorem Rep.diagonal_unique (h : Rep G O A R J e d) (ho : Outer G O A)
    (h' : Rep G O A S L e d') : d = d' := by
  have h₁ := ho.roots.unique_edge h.root h'.root h.onRoot h'.onRoot
  have h₂ := ho.pages.unique_edge h.page h'.page h.onPage h'.onPage
  subst S L
  rcases h.closure ho h'.newEdge with he|hr|hj
  · exact he.symm
  · exact (h'.freshO (mem_edges.mpr ⟨R,h.root,hr⟩)).elim
  · exact (h'.freshA (mem_edges.mpr ⟨J,h.page,hj⟩)).elim

/-- Pair of replacement faces associated with a marked position. -/
structure Opposite (G : SimpleGraph V) (R J X Y : Finset V) (e d : Sym2 V) : Prop where
  first : G.IsNClique 3 X
  second : G.IsNClique 3 Y
  subX : X ⊆ R ∪ J
  subY : Y ⊆ R ∪ J
  avoidX : e ∉ triangleEdges G X
  avoidY : e ∉ triangleEdges G Y
  join : triangleEdges G Y ∩ triangleEdges G X = {d}

theorem Rep.replacements (ho : Outer G O A) (h : Rep G O A R J e d) :
    ∃ X Y, Opposite G R J X Y e d := by
  revert h
  refine Sym2.inductionOn e fun a b h => ?_
  obtain ⟨z,hza,hzb,rfl⟩ := apex_of_edge (ho.roots.1 _ h.root) h.onRoot
  obtain ⟨x,hxa,hxb,rfl⟩ := apex_of_edge (ho.pages.1 _ h.page) h.onPage
  have hd := unique_extra h.newEdge (fun hd => h.freshO (mem_edges.mpr ⟨_,h.root,hd⟩))
      (fun hd => h.freshA (mem_edges.mpr ⟨_,h.page,hd⟩))
  subst d
  have hzx := (mem_pair_edges.mp h.newEdge).1
  have hab := (mem_pair_edges.mp h.onRoot).1
  have hR := (ho.roots.1 _ h.root).isClique
  have hJ := (ho.pages.1 _ h.page).isClique
  have h₁ : G.IsNClique 3 {z,x,a} := SimpleGraph.is3Clique_iff.mpr
    ⟨z,x,a,hzx,hR (by simp) (by simp) hza,hJ (by simp) (by simp) hxa,rfl⟩
  have h₂ : G.IsNClique 3 {z,x,b} := SimpleGraph.is3Clique_iff.mpr
    ⟨z,x,b,hzx,hR (by simp) (by simp) hzb,hJ (by simp) (by simp) hxb,rfl⟩
  refine ⟨_,_,h₁,h₂,by simp [insert_subset_iff],by simp [insert_subset_iff],?_,?_,?_⟩
  · simp [mem_pair_edges,hzb.symm,hxb.symm,hab.ne.symm]
  · simp [mem_pair_edges,hza.symm,hxa.symm,hab.ne]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_inter.mpr ⟨mem_pair_edges.mpr ⟨hzx,by simp⟩,mem_pair_edges.mpr ⟨hzx,by simp⟩⟩,?_⟩
  intro f hf
  by_contra hn
  have hs := subset_of_two_edges h₂ hn (mem_inter.mp hf).1
    (mem_pair_edges.mpr ⟨hzx,by simp⟩)
    (mem_inter.mp hf).2 (mem_pair_edges.mpr ⟨hzx,by simp⟩)
  have hb : b ∈ ({z,x,a} : Finset V) := hs (by simp)
  simp [hzb.symm,hxb.symm,hab.ne.symm] at hb

theorem Rep.avoids_roots (h : Rep G O A R J e d) (ho : Outer G O A) :
    Disjoint (edges G (O.erase R)) (triangleEdges G (R ∪ J)) := by
  apply disjoint_left.mpr
  intro f hf hu
  obtain ⟨S,hs,hf⟩ := mem_edges.mp hf
  obtain ⟨hne,hs⟩ := mem_erase.mp hs
  rcases h.closure ho hu with rfl|hr|hj
  · exact h.freshO (mem_edges.mpr ⟨_,hs,hf⟩)
  · exact hne (ho.roots.unique_edge hs h.root hf hr)
  · exact hne ((ho.blue _ h.page).unique ho.roots hs h.root
      (meet_iff.mpr ⟨f,hf,hj⟩) h.toSpine.meet)

theorem Rep.avoids_pages (h : Rep G O A R J e d) (ho : Outer G O A) :
    Disjoint (edges G (A.erase J)) (triangleEdges G (R ∪ J)) := by
  apply disjoint_left.mpr
  intro f hf hu
  obtain ⟨L,hl,hf⟩ := mem_edges.mp hf
  obtain ⟨hne,hl⟩ := mem_erase.mp hl
  rcases h.closure ho hu with rfl|hr|hj
  · exact h.freshA (mem_edges.mpr ⟨_,hl,hf⟩)
  · exact hne (ho.page_unique h.root hl h.page (meet_iff.mpr ⟨f,hr,hf⟩) h.toSpine.meet)
  · exact hne (ho.pages.unique_edge hl h.page hf hj)

/-- Rotate one representative. -/
theorem Rep.rotate (h : Rep G O A R J e d) (ho : Outer G O A)
    (hr : Opposite G R J X Y e d) :
    Outer G (O.erase R ∪ {X}) (A.erase J ∪ {Y}) ∧ (A.erase J ∪ {Y}).card = A.card := by
  have hrX : Disjoint (edges G (O.erase R)) (edges G {X}) := by
    rw [edges_singleton]
    exact (h.avoids_roots ho).mono_right (Marked.edges_sub hr.subX)
  have hpY : Disjoint (edges G (A.erase J)) (edges G {Y}) := by
    rw [edges_singleton]
    exact (h.avoids_pages ho).mono_right (Marked.edges_sub hr.subY)
  have hO := ho.roots.of_subset (erase_subset R O)
  have hA := ho.pages.of_subset (erase_subset J A)
  have hk : (O.erase R ∪ {X}).card = O.card := by
    rw [card_union_of_disjoint (hO.disjoint_of_edges hrX),card_singleton,
      card_erase_add_one h.root]
  have ha : (A.erase J ∪ {Y}).card = A.card := by
    rw [card_union_of_disjoint (hA.disjoint_of_edges hpY),card_singleton,
      card_erase_add_one h.page]
  refine ⟨⟨hO.union (Packing.single hr.first) hrX,fun _ ht => hk.symm ▸ ho.max _ ht,
    hA.union (Packing.single hr.second) hpY,?_⟩,ha⟩
  intro T ht
  unfold OneBlue
  rw [edges_union,edges_singleton,inter_union_distrib_left]
  rcases mem_union.mp ht with ht|ht
  · have hdis := (h.avoids_pages ho).mono_left
      (show triangleEdges G T ⊆ edges G (A.erase J) from
         fun _ hf => mem_edges.mpr ⟨_,ht,hf⟩)
    have hdis' := hdis.mono_right (Marked.edges_sub hr.subX)
    rw [disjoint_iff_inter_eq_empty.mp hdis',union_empty]
    have he : triangleEdges G T ∩ edges G (O.erase R) = triangleEdges G T ∩ edges G O := by
      refine Subset.antisymm (inter_subset_inter_left (edges_mono (erase_subset _ _))) ?_
      intro f hf
      obtain ⟨hT,hf⟩ := mem_inter.mp hf
      obtain ⟨U,hu,hu'⟩ := mem_edges.mp hf
      have hne : U ≠ R := by
        rintro rfl
        exact disjoint_left.mp hdis hT (Marked.edges_sub subset_union_left hu')
      exact mem_inter.mpr ⟨hT,mem_edges.mpr ⟨U,mem_erase.mpr ⟨hne,hu⟩,hu'⟩⟩
    rw [he]
    exact ho.blue _ (mem_erase.mp ht).2
  rw [mem_singleton.mp ht, hr.join,
    disjoint_iff_inter_eq_empty.mp ((h.avoids_roots ho).mono_right
      (Marked.edges_sub hr.subY)).symm,empty_union,card_singleton]

#print axioms Rep.rotate
end Tuza.Coloring
