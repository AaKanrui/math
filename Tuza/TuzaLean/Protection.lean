import TuzaLean.Turn

/-!
# Why the marked spines need no crossing rule

A triangle having an edge outside the protected set can use at most one
edge of a given position. Rotate a marked position it meets on the spine.
Optimality forces the triangle onto a second spine. If this too was marked,
the second rotation is admissible because the diagonals are different;
there is then no blue edge left. Thus at least one spine is unmarked.
-/

noncomputable section
namespace Tuza.Coloring
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {R J S L X Y W : Finset V}
    {O A P O' A' : Finset (Finset V)} {e f d d' t g : Sym2 V}

/-- A triangle with a specified edge outside the protected set. -/
structure Outside (G : SimpleGraph V) (O A P : Finset (Finset V))
    (W : Finset V) (t : Sym2 V) : Prop where
  tri : G.IsNClique 3 W
  edge : t ∈ triangleEdges G W
  red : t ∉ edges G O
  offA : t ∉ edges G A
  offP : t ∉ edges G P
  away : ∀ R ∈ O, ∀ J ∈ A, Meet G R J → t ∉ triangleEdges G (R ∪ J)

/-- Every support contributes at most one edge to an exposed triangle. -/
theorem at_most_one (hw : G.IsNClique 3 W) (ht : t ∈ triangleEdges G W)
    (hn : t ∉ triangleEdges G S) (he : e ∈ triangleEdges G W)
    (hf : f ∈ triangleEdges G W) (he' : e ∈ triangleEdges G S)
    (hf' : f ∈ triangleEdges G S) : e = f := by
  by_contra hne
  exact hn (Marked.edges_sub (subset_of_two_edges hw hne he hf he' hf') ht)

/-- A replacement changes the set of blue (or outer) edges of W by
deleting its spine, and cannot introduce any new such edge. -/
theorem cut {T : Finset (Finset V)}
    (hw : G.IsNClique 3 W) (ht : t ∈ triangleEdges G W)
    (hn : t ∉ triangleEdges G S) (he : e ∈ triangleEdges G W)
    (hp : Packing G T) (hr : R ∈ T) (hs : R ⊆ S) (her : e ∈ triangleEdges G R)
    (hx : X ⊆ S) (heX : e ∉ triangleEdges G X)
    (hf : f ∈ triangleEdges G W) (hnew : f ∈ edges G (T.erase R ∪ {X})) :
    f ∈ edges G T ∧ f ≠ e := by
  rw [edges_union,edges_singleton] at hnew
  rcases mem_union.mp hnew with hnew|hnew
  · refine ⟨edges_mono (erase_subset _ _) hnew,?_⟩
    rintro rfl
    obtain ⟨U,hu,he⟩ := mem_edges.mp hnew
    exact (mem_erase.mp hu).1 (hp.unique_edge (mem_erase.mp hu).2 hr he her)
  have heq := at_most_one hw ht hn he hf (Marked.edges_sub hs her) (Marked.edges_sub hx hnew)
  exact (heX (heq.symm ▸ hnew)).elim

theorem Rep.keeps (r : Rep G O A R J e d) (ho : Outer G O A)
    (hx : Opposite G R J X Y e d)
    (r' : Rep G O A S L f d') (hne : f ≠ e) (hdd : d' ≠ d) :
    Rep G (O.erase R ∪ {X}) (A.erase J ∪ {Y}) S L f d' := by
  have hR : S ≠ R := fun h => hne (r'.toSpine.unique ho r.toSpine h)
  have hJ : L ≠ J := by
    intro h
    subst L
    exact hR ((ho.blue _ r.page).unique ho.roots r'.root r.root r'.toSpine.meet r.toSpine.meet)
  have hnew : d' ∉ triangleEdges G (R ∪ J) := by
    intro hd'
    rcases r.closure ho hd' with he|hr|hj
    · exact hdd he
    · exact r'.freshO (mem_edges.mpr ⟨_,r.root,hr⟩)
    · exact r'.freshA (mem_edges.mpr ⟨_,r.page,hj⟩)
  refine ⟨⟨mem_union_left _ (mem_erase.mpr ⟨hR,r'.root⟩),
      mem_union_left _ (mem_erase.mpr ⟨hJ,r'.page⟩),r'.onRoot,r'.onPage⟩,r'.newEdge,?_,?_⟩
  · rw [edges_union,edges_singleton]
    intro hd'
    exact (mem_union.mp hd').elim (fun he => r'.freshO (edges_mono (erase_subset _ _) he))
      (fun he => hnew (Marked.edges_sub hx.subX he))
  rw [edges_union,edges_singleton]
  intro hd'
  exact (mem_union.mp hd').elim (fun he => r'.freshA (edges_mono (erase_subset _ _) he))
    (fun he => hnew (Marked.edges_sub hx.subY he))

theorem forced_third (ho : Outer G O A) (hw : G.IsNClique 3 W)
    (hg : g ∈ triangleEdges G W) (ht : t ∈ triangleEdges G W)
    (hgt : g ≠ t) (hng : g ∉ edges G O) (hnt : t ∉ edges G O) :
    ∃ f ∈ triangleEdges G W, f ∈ edges G O ∧ triangleEdges G W = {g,f,t} ∧ OneBlue G O W := by
  obtain ⟨f,hf⟩ := card_pos.mp (ho.no_all_red hw)
  obtain ⟨hfw,hfo⟩ := mem_inter.mp hf
  have hgf : g ≠ f := fun he => hng (he.symm ▸ hfo)
  have hft : f ≠ t := fun he => hnt (he ▸ hfo)
  have hshape : triangleEdges G W = {g,f,t} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hg (insert_subset hfw (singleton_subset_iff.mpr ht)))
    exact (triangleEdges_card_le_three hw).trans (card_eq_three.mpr ⟨g,f,t,hgf,hgt,hft,rfl⟩).ge
  refine ⟨f,hfw,hfo,hshape,card_eq_one.mpr ⟨f,eq_singleton_iff_unique_mem.mpr ⟨hf,?_⟩⟩⟩
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_inter.mp hd
  rw [hshape] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact (hng hd').elim
  · rfl
  · exact (hnt hd').elim

theorem must_hit_page (h : Optimal G O A P) (ho : Outer G O' A') (ha : A'.card = A.card)
    (hw : G.IsNClique 3 W) (hb : OneBlue G O' W) :
    ∃ f ∈ triangleEdges G W, f ∈ edges G A' := by
  by_contra hn
  have hd : Disjoint (edges G A') (edges G {W}) := by
    rw [edges_singleton]
    exact disjoint_left.mpr fun f hf hg => hn ⟨f,hg,hf⟩
  have h' : Outer G O' (A' ∪ {W}) := by
    refine ⟨ho.roots,ho.max,ho.pages.union (Packing.single hw) hd,?_⟩
    intro T ht
    rcases mem_union.mp ht with ht|ht
    · exact ho.blue _ ht
    rwa [mem_singleton.mp ht]
  have hh := h.outerMax h'
  rw [card_union_of_disjoint (ho.pages.disjoint_of_edges hd),card_singleton,ha] at hh
  omega

/-- The set M of marked spines is paired injectively with fresh opposites.
The formulation needs only an injective choice, not all possible marks. -/
structure Marks (G : SimpleGraph V) (O A : Finset (Finset V)) (M : Finset (Sym2 V)) : Prop where
  witnesses : ∀ e ∈ M, ∃ R J d, Rep G O A R J e d ∧
    ∀ f ∈ M, ∀ S L, Rep G O A S L f d → f = e

/-- A mark forbids use as the unique spine of W. If there is a second
mark, both rotations can be performed without a collision. -/
theorem Outside.avoid_spines {M : Finset (Sym2 V)} (w : Outside G O A P W t)
    (h : Optimal G O A P) (hm : Marks G O A M)
    (hall : ∀ i ∈ triangleEdges G W, i ∈ edges G O → i ∈ edges G A → i ∈ M)
    (he : e ∈ triangleEdges G W) (heo : e ∈ edges G O) (hea : e ∈ edges G A) : False := by
  obtain ⟨R,J,d,r,hunique⟩ := hm.witnesses e (hall _ he heo hea)
  obtain ⟨X,Y,hx⟩ := r.replacements h.outer
  obtain ⟨ho,ha⟩ := r.rotate h.outer hx
  have hu := w.away R r.root J r.page r.toSpine.meet
  have hO {f} := cut w.tri w.edge hu he h.outer.roots r.root subset_union_left r.onRoot
    hx.subX hx.avoidX (f := f)
  have hA {f} := cut w.tri w.edge hu he h.outer.pages r.page subset_union_right r.onPage
    hx.subY hx.avoidY (f := f)
  have he' : e ∉ edges G (O.erase R ∪ {X}) := fun h' => (hO he h').2 rfl
  have ht' : t ∉ edges G (O.erase R ∪ {X}) := fun h' => w.red (hO w.edge h').1
  have het : e ≠ t := fun heq => w.red (heq ▸ heo)
  obtain ⟨f,hf,hfo,hshape,hb⟩ := forced_third ho w.tri he w.edge het he' ht'
  obtain ⟨a,haW,haA⟩ := must_hit_page h ho ha w.tri hb
  have hfa : a = f := by
    have hfa := hA haW haA
    rw [hshape] at haW
    simp only [mem_insert,mem_singleton] at haW
    rcases haW with rfl|rfl|rfl
    · exact (hfa.2 rfl).elim
    · rfl
    exact (w.offA hfa.1).elim
  subst a
  obtain ⟨hfO,hne⟩ := hO hf hfo
  have hfM := hall _ hf hfO (hA hf haA).1
  obtain ⟨S,L,d',r',_⟩ := hm.witnesses f hfM
  have hdd : d' ≠ d := by
    rintro rfl
    exact hne (hunique _ hfM S L r')
  have hkeep := r.keeps h.outer hx r' hne hdd
  obtain ⟨X',Y',hy⟩ := hkeep.replacements ho
  have hfinal := (hkeep.rotate ho hy).1
  obtain ⟨i,hi⟩ := card_pos.mp (hfinal.no_all_red w.tri)
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  have hcut := cut w.tri w.edge (w.away _ r'.root _ r'.page r'.toSpine.meet)
    hf ho.roots hkeep.root subset_union_left hkeep.onRoot hy.subX hy.avoidX hi hi'
  rw [hshape] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact he' hcut.1
  · exact hcut.2 rfl
  exact ht' hcut.1

/-- Away from the spines, a triangle meeting the pages has the required
three-edge form, with its blue edge on an unpaired root. -/
theorem Outside.raw (w : Outside G O A P W t) (ho : Outer G O A)
    (hsp : ∀ e ∈ triangleEdges G W, e ∈ edges G O → e ∈ edges G A → False)
    (ha : ¬ Disjoint (edges G A) (triangleEdges G W)) :
    ∃ J g e, Boundary.Raw G O A P J W g e t := by
  obtain ⟨g,hga,hg⟩ := not_disjoint_iff.mp ha
  have hng : g ∉ edges G O := fun he => hsp _ hg he hga
  obtain ⟨e,he,heo,hshape,_⟩ := forced_third ho w.tri hg w.edge
    (fun h => w.offA (h ▸ hga)) hng w.red
  obtain ⟨J,hj,hgj⟩ := mem_edges.mp hga
  refine ⟨J,g,e,w.tri,hj,hgj,hng,?_,w.offA,w.red,w.offP,hshape⟩
  obtain ⟨R,hr,her⟩ := mem_edges.mp heo
  suffices R ∉ touched G O A from mem_edges.mpr ⟨R,mem_sdiff.mpr ⟨hr,this⟩,her⟩
  intro hp
  obtain ⟨_,L,hl,hm⟩ := mem_touched_iff.mp hp
  have hno : Disjoint (triangleEdges G W) (triangleEdges G L) := by
    apply disjoint_left.mpr
    intro d hd hd'
    have heq := at_most_one w.tri w.edge (w.away _ hr _ hl hm) he hd
      (Marked.edges_sub subset_union_left her) (Marked.edges_sub subset_union_right hd')
    exact hsp _ he heo (mem_edges.mpr ⟨L,hl,heq.symm ▸ hd'⟩)
  have ho' := ho.flip (singleton_subset_iff.mpr hl)
  obtain ⟨d,hd⟩ := card_pos.mp (ho'.no_all_red w.tri)
  obtain ⟨hd,hd'⟩ := mem_inter.mp hd
  rw [turned,edges_union,edges_singleton,Boundary.paired_eq ho hl hr hm] at hd'
  rcases mem_union.mp hd' with hd'|hd'
  · have hdb := edges_mono sdiff_subset hd'
    rw [hshape] at hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact hng hdb
    · obtain ⟨S,hs,hs'⟩ := mem_edges.mp hd'
      exact (mem_sdiff.mp hs).2 (mem_singleton.mpr
        (ho.roots.unique_edge (mem_sdiff.mp hs).1 hr hs' her))
    exact w.red hdb
  exact disjoint_left.mp hno hd hd'

#print axioms Outside.avoid_spines
#print axioms Outside.raw

end Tuza.Coloring
