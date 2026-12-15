import TuzaLean.Optimal

/-! Vuong §§5–6: an optimal packing's free pages and auxiliary covers. -/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {Q W T : Finset V} {e : Sym2 V}

def bluePart (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) :
    Finset (Sym2 V) := triangleEdges G T ∩ edges G O

def redPart (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) :
    Finset (Sym2 V) := triangleEdges G T \ edges G O

def FreePage (G : SimpleGraph V) (O A P : Finset (Finset V)) (Q W : Finset V) : Prop :=
  G.IsNClique 3 W ∧ Disjoint (edges G A) (triangleEdges G W) ∧
    TwoBlue G O W ∧ redPart G O W = redPart G O Q ∧
    Disjoint (bluePart G O W) (edges G P)

def repeatedSources (G : SimpleGraph V) (O A P : Finset (Finset V)) : Finset (Finset V) :=
  (P.filter (TwoBlue G O)).filter (fun Q => ∃ W U, W ≠ U ∧
    FreePage G O A P Q W ∧ FreePage G O A P Q U)

def singleSources (G : SimpleGraph V) (O A P : Finset (Finset V)) : Finset (Finset V) :=
  (P.filter (TwoBlue G O)).filter (fun Q => ∃! W, FreePage G O A P Q W)

theorem triangleEdges_card_eq_three (ht : G.IsNClique 3 T) :
    (triangleEdges G T).card = 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  have hs : ({s(a,b),s(a,c),s(b,c)} : Finset (Sym2 V)) ⊆ triangleEdges G {a,b,c} := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_pair_edges.mpr ⟨hab,by simp,by simp⟩
    · exact mem_pair_edges.mpr ⟨hac,by simp,by simp⟩
    · exact mem_pair_edges.mpr ⟨hbc,by simp,by simp⟩
  have hcard : ({s(a,b),s(a,c),s(b,c)} : Finset (Sym2 V)).card = 3 := by
    have hn₁ := hab.ne
    have hn₂ := hac.ne
    have hn₃ := hbc.ne
    simp [Finset.card_insert_of_not_mem, Sym2.eq_iff, hn₁, hn₂, hn₃]
  exact le_antisymm (triangleEdges_card_le_three ht)
    (hcard ▸ Finset.card_le_card hs)

theorem redPart_card (ht : G.IsNClique 3 T) :
    (redPart G O T).card + (bluePart G O T).card = 3 := by
  unfold redPart bluePart
  rw [Finset.card_sdiff_add_card_inter, triangleEdges_card_eq_three ht]

theorem redPart_single (ht : G.IsNClique 3 T) (hb : TwoBlue G O T) :
    (redPart G O T).card = 1 := by
  have hc := redPart_card (O := O) ht
  change (bluePart G O T).card = 2 at hb
  omega

theorem no_red_of_threeBlue (ht : G.IsNClique 3 T) (hb : ThreeBlue G O T) :
    redPart G O T = ∅ := by
  apply Finset.card_eq_zero.mp
  have hc := redPart_card (O := O) ht
  change (bluePart G O T).card = 3 at hb
  omega

theorem Optimal.free_of_avoids (h : Optimal G O A P) (hw : G.IsNClique 3 W)
    (ha : Disjoint (edges G A) (triangleEdges G W))
    (hb : Disjoint (triangleEdges G W) (edges G O ∩ edges G P)) :
    ∃ Q ∈ P.filter (TwoBlue G O), FreePage G O A P Q W := by
  obtain ⟨e,he,heK⟩ := Finset.not_disjoint_iff.mp (h.hits_triangle hw)
  rw [edges_union] at heK
  have hep : e ∈ edges G P := (Finset.mem_union.mp heK).resolve_left
    (fun hA => Finset.disjoint_left.mp ha hA he)
  obtain ⟨Q,hQ,hqe⟩ := mem_edges.mp hep
  have hr : e ∉ edges G O := fun ho =>
    Finset.disjoint_left.mp hb he (Finset.mem_inter.mpr ⟨ho,hep⟩)
  have hrw : e ∈ redPart G O W := Finset.mem_sdiff.mpr ⟨he,hr⟩
  have hrq : e ∈ redPart G O Q := Finset.mem_sdiff.mpr ⟨hqe,hr⟩
  have hTwoW := (h.residual hw ha).resolve_right
    (fun hThree => by simp [no_red_of_threeBlue hw hThree] at hrw)
  have hq := h.pack.1 Q hQ
  have hTwoQ := (h.classification Q hQ).resolve_right
    (fun hThree => by simp [no_red_of_threeBlue hq hThree] at hrq)
  have hredW : redPart G O W = {e} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrw)
      (by rw [redPart_single hw hTwoW, Finset.card_singleton])).symm
  have hredQ : redPart G O Q = {e} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrq)
      (by rw [redPart_single hq hTwoQ, Finset.card_singleton])).symm
  refine ⟨Q,Finset.mem_filter.mpr ⟨hQ,hTwoQ⟩,hw,ha,hTwoW,hredW.trans hredQ.symm,?_⟩
  exact Finset.disjoint_left.mpr fun f hf hp =>
    Finset.disjoint_left.mp hb (Finset.mem_inter.mp hf).1 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).2,hp⟩)

theorem freePage_single_or_repeated (hQ : Q ∈ P.filter (TwoBlue G O))
    (hw : FreePage G O A P Q W) :
    Q ∈ singleSources G O A P ∨ Q ∈ repeatedSources G O A P := by
  by_cases hh : ∀ U, FreePage G O A P Q U → U = W
  · exact Or.inl (Finset.mem_filter.mpr ⟨hQ,⟨W,hw,hh⟩⟩)
  · push_neg at hh
    obtain ⟨U,hu,hn⟩ := hh
    exact Or.inr (Finset.mem_filter.mpr ⟨hQ,W,U,Ne.symm hn,hw,hu⟩)

def repeatedBases (G : SimpleGraph V) (O A P : Finset (Finset V)) : Finset (Sym2 V) :=
  (repeatedSources G O A P).biUnion (redPart G O)

theorem repeatedBases_card_le (h : Optimal G O A P) :
    (repeatedBases G O A P).card ≤ (repeatedSources G O A P).card := by
  unfold repeatedBases
  refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
  calc
    _ = ∑ Q ∈ repeatedSources G O A P, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      exact redPart_single (h.pack.1 _ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
    _ = _ := by simp

/-- Part of the residual cover not already provided by outer pages and
occupied blue edges. \`Y\` consists of blue centers covering the single pages.
The greedy choice and the extra properties needed for §§5.2–6 are separate. -/
theorem Optimal.residual_cover_extras (h : Optimal G O A P)
    (Y : Finset (Sym2 V))
    (hy : ∀ Q ∈ singleSources G O A P, ∀ W, FreePage G O A P Q W →
      ∃ e ∈ Y, e ∈ bluePart G O W)
    (hw : G.IsNClique 3 W)
    (ha : Disjoint (edges G A) (triangleEdges G W))
    (hb : Disjoint (triangleEdges G W) (edges G O ∩ edges G P)) :
    ∃ e ∈ repeatedBases G O A P ∪ Y, Supports W e := by
  obtain ⟨Q,hQ,hf⟩ := h.free_of_avoids hw ha hb
  rcases freePage_single_or_repeated hQ hf with hs|hr
  · obtain ⟨e,he,heW⟩ := hy Q hs W hf
    exact ⟨e,Finset.mem_union_right _ he,
      (mem_triangleEdges.mp (Finset.mem_inter.mp heW).1).2⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (redPart G O W).card from
      by rw [redPart_single hw hf.2.2.1]; decide)
    have heQ : e ∈ redPart G O Q := hf.2.2.2.1 ▸ he
    exact ⟨e,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q,hr,heQ⟩),
      (mem_triangleEdges.mp (Finset.mem_sdiff.mp he).1).2⟩

/-- Vuong, Proposition 5.1. Given graph-edge centers for the single pages, the
displayed cover follows from the verified optimal packing. Its count is written
without subtraction: \( |C|+p≤3(a+m)+h+y \). -/
theorem Optimal.residual_cover_simple (h : Optimal G O A P)
    (Y : Finset (Sym2 V)) (hyG : ∀ e ∈ Y, e ∈ G.edgeSet)
    (hy : ∀ Q ∈ singleSources G O A P, ∀ W, FreePage G O A P Q W →
      ∃ e ∈ Y, e ∈ bluePart G O W) :
    ∃ C, Cover G C ∧ C.card + (P.filter (TwoBlue G O)).card ≤
      3 * (A.card + P.card) + (repeatedSources G O A P).card + Y.card := by
  let B := edges G O ∩ edges G P
  let C := edges G A ∪ B ∪ (repeatedBases G O A P ∪ Y)
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h₁|h₂
    · rcases Finset.mem_union.mp h₁ with hA|hB
      · obtain ⟨T,_,ht⟩ := mem_edges.mp hA
        exact (mem_triangleEdges.mp ht).1
      · obtain ⟨T,_,ht⟩ := mem_edges.mp (Finset.mem_inter.mp hB).2
        exact (mem_triangleEdges.mp ht).1
    · rcases Finset.mem_union.mp h₂ with hR|hY
      · obtain ⟨T,_,ht⟩ := Finset.mem_biUnion.mp hR
        exact (mem_triangleEdges.mp (Finset.mem_sdiff.mp ht).1).1
      · exact hyG _ hY
  · intro W hw
    by_cases ha : Disjoint (edges G A) (triangleEdges G W)
    · by_cases hb : Disjoint (triangleEdges G W) B
      · obtain ⟨e,he,hs⟩ := h.residual_cover_extras Y hy hw ha hb
        exact ⟨e,Finset.mem_union_right _ he,hs⟩
      · obtain ⟨e,he,heB⟩ := Finset.not_disjoint_iff.mp hb
        exact ⟨e,Finset.mem_union_left _ (Finset.mem_union_right _ heB),
          (mem_triangleEdges.mp he).2⟩
    · obtain ⟨e,heA,he⟩ := Finset.not_disjoint_iff.mp ha
      exact ⟨e,Finset.mem_union_left _ (Finset.mem_union_left _ heA),
        (mem_triangleEdges.mp he).2⟩
  · have ha : (edges G A).card ≤ A.card * 3 :=
      Finset.card_biUnion_le_card_mul A _ 3
        (fun T ht => triangleEdges_card_le_three (h.outer.pages.1 T ht))
    have hb : B.card + (P.filter (TwoBlue G O)).card = 3 * P.card := by
      rw [show B = edges G P ∩ edges G O from Finset.inter_comm ..]
      exact h.pack.source_account h.classification
    have hr := repeatedBases_card_le h
    have hc := Finset.card_union_le (edges G A ∪ B) (repeatedBases G O A P ∪ Y)
    have hp := Finset.card_union_le (edges G A) B
    have hq := Finset.card_union_le (repeatedBases G O A P) Y
    change C.card + _ ≤ _
    change C.card ≤ _ at hc
    omega


/-- An ordered partition of the single pages: each step takes every remaining
page containing a side of maximum remaining incidence. -/
inductive GreedyGrouping {ι E : Type*} (sides : ι → Finset E) :
    Finset ι → List (E × Finset ι) → Prop
  | nil : GreedyGrouping sides ∅ []
  | cons {S : Finset ι} {e : E} {gs : List (E × Finset ι)}
      (nonempty : (S.filter (fun i => e ∈ sides i)).Nonempty)
      (maximum : ∀ f, (S.filter (fun i => f ∈ sides i)).card ≤
        (S.filter (fun i => e ∈ sides i)).card)
      (tail : GreedyGrouping sides (S \ S.filter (fun i => e ∈ sides i)) gs) :
      GreedyGrouping sides S ((e, S.filter (fun i => e ∈ sides i)) :: gs)

namespace GreedyGrouping

variable {ι E : Type*} {sides : ι → Finset E} {S : Finset ι}
  {gs : List (E × Finset ι)} {i j : ι} {e : E} {B : Finset ι}

theorem exists_grouping (S : Finset ι) (hn : ∀ i ∈ S, (sides i).Nonempty) :
    ∃ gs, GreedyGrouping sides S gs := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨f,hf⟩ := hn i hi
    let freq := fun k : E => (S.filter (fun j => k ∈ sides j)).card
    let candidates := S.biUnion sides
    have hc : candidates.Nonempty := ⟨f,Finset.mem_biUnion.mpr ⟨i,hi,hf⟩⟩
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image candidates freq hc
    obtain ⟨j,hj,hej⟩ := Finset.mem_biUnion.mp he
    have hfₑ : (S.filter (fun i => e ∈ sides i)).Nonempty :=
      ⟨j,Finset.mem_filter.mpr ⟨hj,hej⟩⟩
    have hm : ∀ k, freq k ≤ freq e := by
      intro k
      by_cases hk : k ∈ candidates
      · exact hmax k hk
      · have hemp : (S.filter (fun i => k ∈ sides i)) = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨i,hi⟩
          obtain ⟨hiS,hik⟩ := Finset.mem_filter.mp hi
          exact hk (Finset.mem_biUnion.mpr ⟨i,hiS,hik⟩)
        simp [freq,hemp]
    let rem := S \ S.filter (fun i => e ∈ sides i)
    have hlt : rem.card < S.card := by
      dsimp [rem]
      rw [Finset.card_sdiff (Finset.filter_subset _ _)]
      have hp := Finset.card_pos.mpr hfₑ
      have hle := Finset.card_le_card (Finset.filter_subset (fun i => e ∈ sides i) S)
      omega
    have hr : ∀ i ∈ rem, (sides i).Nonempty :=
      fun i hi => hn i (Finset.mem_sdiff.mp hi).1
    obtain ⟨gs,hgs⟩ := exists_grouping rem hr
    exact ⟨_,.cons hfₑ hm hgs⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨[],.nil⟩
termination_by S.card

theorem member (h : GreedyGrouping sides S gs) (hi : i ∈ S) :
    ∃ t ∈ gs, i ∈ t.2 ∧ t.1 ∈ sides i := by
  induction h with
  | nil => simp at hi
  | @cons S e gs hn hm htail ih =>
    by_cases he : e ∈ sides i
    · exact ⟨_,List.mem_cons_self,Finset.mem_filter.mpr ⟨hi,he⟩,he⟩
    · obtain ⟨t,ht,hit,he'⟩ := ih (Finset.mem_sdiff.mpr ⟨hi,by simp [he]⟩)
      exact ⟨t,List.mem_cons_of_mem _ ht,hit,he'⟩

theorem members (h : GreedyGrouping sides S gs) (ht : (e,B) ∈ gs) :
    ∀ i ∈ B, i ∈ S ∧ e ∈ sides i := by
  induction h with
  | nil => simp at ht
  | @cons S e' gs hn hm htail ih =>
    intro i hi
    rcases List.mem_cons.mp ht with ht|ht
    · cases ht
      exact Finset.mem_filter.mp hi
    · obtain ⟨hs,hc⟩ := ih ht i hi
      exact ⟨(Finset.mem_sdiff.mp hs).1,hc⟩

theorem nonempty_blocks (h : GreedyGrouping sides S gs) (ht : (e,B) ∈ gs) :
    B.Nonempty := by
  induction h with
  | nil => simp at ht
  | @cons S e' gs hn hm htail ih =>
    rcases List.mem_cons.mp ht with ht|ht
    · cases ht
      exact hn
    · exact ih ht

theorem centers_nodup (h : GreedyGrouping sides S gs) : (gs.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | @cons S e gs hn hm htail ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro he
    obtain ⟨⟨f,T⟩,ht,hf⟩ := List.mem_map.mp he
    change f = e at hf
    subst f
    obtain ⟨i,hi⟩ := htail.nonempty_blocks ht
    obtain ⟨hs,he'⟩ := htail.members ht i hi
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,he'⟩)

/-- Distinct singleton pages cannot share a blue side: by the first singleton,
every remaining side has incidence at most one. -/
theorem singleton_disjoint (h : GreedyGrouping sides S gs)
    (hi : ∃ e, (e,({i} : Finset ι)) ∈ gs)
    (hj : ∃ f, (f,({j} : Finset ι)) ∈ gs)
    (hn : i ≠ j) : Disjoint (sides i) (sides j) := by
  induction h with
  | nil => simp at hi
  | @cons S e gs hne hm htail ih =>
    obtain ⟨ep,hi⟩ := hi
    obtain ⟨eq,hj⟩ := hj
    rcases List.mem_cons.mp hi with h₁|h₁ <;> rcases List.mem_cons.mp hj with h₂|h₂
    · have hsame := congrArg Prod.snd (h₁.trans h₂.symm)
      exact (hn (Finset.singleton_inj.mp hsame)).elim
    · have hsing := congrArg Prod.snd h₁
      change ({i} : Finset ι) = S.filter (fun k => e ∈ sides k) at hsing
      have hif : i ∈ S.filter (fun k => e ∈ sides k) := hsing ▸ Finset.mem_singleton_self i
      have hiS := (Finset.mem_filter.mp hif).1
      have hjS := (Finset.mem_sdiff.mp (htail.members h₂ j (Finset.mem_singleton_self j)).1).1
      apply Finset.disjoint_left.mpr
      intro v hiv hjv
      have hs : ({i,j} : Finset ι) ⊆ S.filter (fun i => v ∈ sides i) := by
        simp [Finset.insert_subset_iff,hiS,hiv,hjS,hjv]
      have hcard := Finset.card_le_card hs
      have hf := hm v
      rw [←hsing,Finset.card_singleton] at hf
      rw [Finset.card_pair hn] at hcard
      omega
    · have hsing := congrArg Prod.snd h₂
      change ({j} : Finset ι) = S.filter (fun k => e ∈ sides k) at hsing
      have hjf : j ∈ S.filter (fun k => e ∈ sides k) := hsing ▸ Finset.mem_singleton_self j
      have hjS := (Finset.mem_filter.mp hjf).1
      have hiS := (Finset.mem_sdiff.mp (htail.members h₁ i (Finset.mem_singleton_self i)).1).1
      apply Finset.disjoint_left.mpr
      intro v hiv hjv
      have hs : ({i,j} : Finset ι) ⊆ S.filter (fun i => v ∈ sides i) := by
        simp [Finset.insert_subset_iff,hiS,hiv,hjS,hjv]
      have hcard := Finset.card_le_card hs
      have hf := hm v
      rw [←hsing,Finset.card_singleton] at hf
      rw [Finset.card_pair hn] at hcard
      omega
    · exact ih ⟨ep,h₁⟩ ⟨eq,h₂⟩

end GreedyGrouping


/-- A total page selector. Only its values on single sources are used below. -/
def chosenPage (G : SimpleGraph V) (O A P : Finset (Finset V)) (Q : Finset V) : Finset V :=
  if h : ∃ W, FreePage G O A P Q W then Classical.choose h else ∅

theorem chosenPage_free (hs : Q ∈ singleSources G O A P) :
    FreePage G O A P Q (chosenPage G O A P Q) := by
  have he : ∃ W, FreePage G O A P Q W := (Finset.mem_filter.mp hs).2.exists
  unfold chosenPage
  rw [dif_pos he]
  exact Classical.choose_spec he

theorem chosenPage_unique (hs : Q ∈ singleSources G O A P)
    (hw : FreePage G O A P Q W) : chosenPage G O A P Q = W := by
  obtain ⟨T,ht,huniq⟩ := (Finset.mem_filter.mp hs).2
  exact (huniq _ (chosenPage_free hs)).trans (huniq _ hw).symm

def singleSides (G : SimpleGraph V) (O A P : Finset (Finset V)) (Q : Finset V) :
    Finset (Sym2 V) := bluePart G O (chosenPage G O A P Q)

def groupingCenters {ι E : Type*} (gs : List (E × Finset ι)) : Finset E :=
  (gs.map Prod.fst).toFinset

theorem optimal_greedyGrouping :
    ∃ gs, GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs := by
  apply GreedyGrouping.exists_grouping
  intro Q hQ
  apply Finset.card_pos.mp
  have hp := (chosenPage_free hQ).2.2.1
  change (singleSides G O A P Q).card = 2 at hp
  omega

theorem actual_singlePage_center
    (h : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hQ : Q ∈ singleSources G O A P) (hw : FreePage G O A P Q W) :
    ∃ e ∈ groupingCenters gs, e ∈ bluePart G O W := by
  obtain ⟨t,ht,_,he⟩ := h.member hQ
  have htc : t.1 ∈ groupingCenters gs := by
    simp only [groupingCenters, List.mem_toFinset]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  refine ⟨t.1,htc,?_⟩
  unfold singleSides at he
  rw [chosenPage_unique hQ hw] at he
  exact he

theorem actual_center_in_graph
    (h : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    ∀ e ∈ groupingCenters gs, e ∈ G.edgeSet := by
  intro e he
  simp only [groupingCenters, List.mem_toFinset] at he
  obtain ⟨⟨e',T⟩,ht,he'⟩ := List.mem_map.mp he
  change e' = e at he'
  subst e'
  obtain ⟨Q,hQ⟩ := h.nonempty_blocks ht
  have heQ := (h.members ht Q hQ).2
  exact (mem_triangleEdges.mp (Finset.mem_inter.mp heQ).1).1

theorem groupingCenters_card
    {ι E : Type*} {sides : ι → Finset E} {S : Finset ι}
    {gs : List (E × Finset ι)} (h : GreedyGrouping sides S gs) :
    (groupingCenters gs).card = gs.length := by
  simpa [groupingCenters] using (List.toFinset_card_of_nodup h.centers_nodup)

theorem Optimal.residual_cover_grouped (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    ∃ C, Cover G C ∧ C.card + (P.filter (TwoBlue G O)).card ≤
      3 * (A.card + P.card) + (repeatedSources G O A P).card + gs.length := by
  rw [←groupingCenters_card hg]
  exact h.residual_cover_simple (groupingCenters gs)
    (actual_center_in_graph hg) (fun _ hs _ hW => actual_singlePage_center hg hs hW)

theorem Optimal.residual_cover_extras_grouped (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hw : G.IsNClique 3 W)
    (ha : Disjoint (edges G A) (triangleEdges G W))
    (hb : Disjoint (triangleEdges G W) (edges G O ∩ edges G P)) :
    ∃ e ∈ repeatedBases G O A P ∪ groupingCenters gs, Supports W e :=
  h.residual_cover_extras (groupingCenters gs)
    (fun Q hs W hW => actual_singlePage_center hg hs hW) hw ha hb

#print axioms optimal_greedyGrouping
#print axioms Optimal.residual_cover_grouped

#print axioms GreedyGrouping.singleton_disjoint
#print axioms Optimal.residual_cover_simple
end Tuza

