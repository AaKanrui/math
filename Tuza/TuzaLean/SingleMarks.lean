import TuzaLean.PrivatePage
import TuzaLean.FaceState

/-!
# The critical inequality for every greedy grouping of a score maximizer

The grouped pages determine the singletons L and their private subfamily.
We count distinct hinges via an image. The equivalence `mem_privateHinges`
shows this image counts all the hinges even if different choices of marks
are possible for the same source.
-/

noncomputable section
namespace Tuza.FaceStats
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {q : Finset V} {e : Sym2 V}
  {tau x r d : ℕ}

def singles (G : SimpleGraph V) (O A P : Finset (Finset V))
    (gs : List (Sym2 V × Finset (Finset V))) :=
  (singleSources G O A P).filter fun q => ∃ e, (e,{q}) ∈ gs

def privateSingles (G : SimpleGraph V) (O A P : Finset (Finset V))
    (gs : List (Sym2 V × Finset (Finset V))) :=
  (singles G O A P gs).filter fun q =>
    ∃ m : Marked.Mark V, Marked.Private G O (A ∪ P) m ∧ m.owner = q

def privateMark (q : privateSingles G O A P gs) : Marked.Mark V :=
  Classical.choose (mem_filter.mp q.property).2

def privateHinges (G : SimpleGraph V) (O A P : Finset (Finset V))
    (gs : List (Sym2 V × Finset (Finset V))) :=
  (univ : Finset (privateSingles G O A P gs)).image (fun q => (privateMark q).hinge)

theorem mem_singles (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    q ∈ singles G O A P gs ↔ ∃ e, (e,{q}) ∈ gs := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  rintro ⟨e,h⟩
  exact mem_filter.mpr ⟨(hg.members h q (mem_singleton_self q)).1,e,h⟩

theorem privateMark_spec (a : privateSingles G O A P gs) :
    Marked.Private G O (A ∪ P) (privateMark a) ∧ (privateMark a).owner = a.val :=
  Classical.choose_spec (mem_filter.mp a.property).2

theorem privateMark_owner (a : privateSingles G O A P gs) : (privateMark a).owner = a.val :=
  (privateMark_spec a).2

theorem privateMark_private (a : privateSingles G O A P gs) :
    Marked.Private G O (A ∪ P) (privateMark a) := (privateMark_spec a).1

theorem privateMark_blue (a : privateSingles G O A P gs) :
    TwoBlue G O (privateMark a).owner := by
  rw [privateMark_owner]
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp a.property).1).1).1).2

theorem privateMark_inj :
    Set.InjOn (fun a : privateSingles G O A P gs => (privateMark a).owner) (↑(univ : Finset (privateSingles G O A P gs))) := by
  intro a _ b _ hab
  simp only [privateMark_owner] at hab
  exact Subtype.ext hab

theorem privateMark_sides (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (a b : privateSingles G O A P gs) (hn : a ≠ b) :
    Disjoint (privateMark a).sides (privateMark b).sides := by
  rw [← (privateMark_private a).chosen_sides h (privateMark_blue a),
      ← (privateMark_private b).chosen_sides h (privateMark_blue b),
      privateMark_owner,privateMark_owner]
  exact hg.singleton_disjoint ((mem_singles hg).mp (mem_filter.mp a.property).1)
    ((mem_singles hg).mp (mem_filter.mp b.property).1) (fun he => hn (Subtype.ext he))

theorem mem_privateHinges (h : Optimal G O A P) :
    e ∈ privateHinges G O A P gs ↔
      ∃ m : Marked.Mark V, Marked.Private G O (A ∪ P) m ∧
        m.owner ∈ singles G O A P gs ∧ m.hinge = e := by
  constructor
  · intro he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    refine ⟨privateMark a,privateMark_private a,?_,rfl⟩
    rw [privateMark_owner]
    exact (mem_filter.mp a.property).1
  rintro ⟨m,hm,hs,rfl⟩
  let a : privateSingles G O A P gs := ⟨m.owner,mem_filter.mpr ⟨hs,m,hm,rfl⟩⟩
  exact mem_image.mpr ⟨a,mem_univ _,
    (privateMark_private a).hinge_eq hm h (privateMark_blue a) (privateMark_owner a)⟩

theorem grouped_gap (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    GapBound G O A P tau (privateHinges G O A P gs).card :=
  gap_bound h ht (fun a _ => privateMark_private a) privateMark_inj
    (fun a _ b _ => privateMark_sides h hg a b)

theorem grouped_score (h : ScoreOptimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    4 * (privateHinges G O A P gs).card ≤ faceScore G O A (A ∪ P) :=
  h.hinges privateMark univ (fun a _ => privateMark_private a)
    (fun a _ => privateMark_blue a) privateMark_inj
    (fun a _ b _ => privateMark_sides h.toOptimal hg a b)

theorem grouped_certificate (h : ScoreOptimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (he : Estimates G O A P tau (privateHinges G O A P gs).card x r d) :
    HasChargedCertificate O.card tau :=
  certificate h ht (fun a _ => privateMark_private a) (fun a _ => privateMark_blue a)
    privateMark_inj (fun a _ b _ => privateMark_sides h.toOptimal hg a b) he

#print axioms mem_privateHinges
#print axioms grouped_gap
#print axioms grouped_score
#print axioms grouped_certificate

end Tuza.FaceStats
