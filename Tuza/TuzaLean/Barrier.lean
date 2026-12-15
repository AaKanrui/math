import TuzaLean.Domains

/-!
# Gluing local cover budgets

Two extra edges yielding an extra packed triangle must be a contact in
one other region. A contact path of length two can be defeated by a
replacement borrowing a single specified bridge from the original region.
Nothing in this file assumes an external packing theorem.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {T : Finset V}
  {D S X Y : Finset (Sym2 V)} {d b k tau : ℕ}
  {P Q : Finset (Finset V)} {a x y z : V} {e f g h : Sym2 V}

/-- An admissible region option. -/
def Fits (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ) (P : Finset (Finset V)) : Prop :=
  Packing G P ∧ P.card = d ∧ edges G P ⊆ D

/-- A set meeting every full option of the region. -/
def Forces (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ) (X : Finset (Sym2 V)) : Prop :=
  ∀ P, Fits G D d P → ¬ Disjoint (edges G P) X

/-- A full option after adding X and deleting Y. -/
def Replace (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ) (X Y : Finset (Sym2 V)) : Prop :=
  ∃ P, Fits G (D ∪ X) d P ∧ Disjoint (edges G P) Y

/-- A packed extra face on adding X and deleting Y. -/
def Raises (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ) (X Y : Finset (Sym2 V)) : Prop :=
  Replace G D (d+1) X Y

def Available (G : SimpleGraph V) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ S

def Contact (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ)
    (S : Finset (Sym2 V)) (e f : Sym2 V) : Prop :=
  e ∈ D \ S ∧ f ∈ D \ S ∧ Forces G D d {e,f}

def FourDistinct (a x y z : V) : Prop :=
  a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Properties of other regions needed to rule out expensive covers.
The four-cycle version of the contact restriction is sufficient. -/
structure Safe (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ)
    (S : Finset (Sym2 V)) : Prop where
  avoid : ∀ e ∉ S, ∃ P, Fits G D d P ∧ e ∉ edges G P
  noTriangle : ∀ a x y, s(a,x) ∈ D \ S → s(x,y) ∈ D \ S → s(a,y) ∈ D \ S → False
  noCycle : ∀ a x y z, FourDistinct a x y z →
    Contact G D d S s(a,x) s(x,y) → Contact G D d S s(x,y) s(y,z) →
    Contact G D d S s(y,z) s(z,a) → False
  bridge : ∀ a x y z, FourDistinct a x y z →
    Contact G D d S s(a,x) s(x,y) → Contact G D d S s(x,y) s(y,z) →
    s(x,z) ∈ G.edgeSet → s(x,z) ∉ D → Replace G D d {s(x,z)} {s(x,y),s(y,z)}

/-- Obligations of one region, discharged globally after the local
properties of all the other regions are known. -/
structure Barrier (G : SimpleGraph V) (D : Finset (Sym2 V)) (d : ℕ)
    (S : Finset (Sym2 V)) : Prop where
  single : ∀ e, Available G S e → Raises G D d {e} ∅ → False
  triangle : ∀ a x y, Available G S s(a,x) → Available G S s(x,y) → Available G S s(a,y) →
    Raises G D d {s(a,x),s(x,y)} ∅ → Raises G D d {s(x,y),s(a,y)} ∅ → False
  cycle : ∀ a x y z, FourDistinct a x y z →
    Available G S s(a,x) → Available G S s(x,y) → Available G S s(y,z) → Available G S s(z,a) →
    Raises G D d {s(a,x),s(x,y)} ∅ → Raises G D d {s(x,y),s(y,z)} ∅ →
    Raises G D d {s(y,z),s(z,a)} ∅ → False
  path : ∀ a x y z, FourDistinct a x y z →
    Available G S s(a,x) → Available G S s(x,y) → Available G S s(y,z) →
    s(x,z) ∈ D → s(x,z) ∈ G.edgeSet →
    Raises G D d {s(a,x),s(x,y)} ∅ → Raises G D d {s(x,y),s(y,z)} {s(x,z)} → False

/-- Two stages: reserve the fixed local set F, then add edges depending on
which edges remain available outside the union S of all reserved sets. -/
def Affordable (G : SimpleGraph V) (D : Finset (Sym2 V)) (d b : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ G.edgeSet) ∧ Safe G D d F ∧
    ∀ S, F ⊆ S → Barrier G D d S →
      ∃ A : Finset (Sym2 V), F.card + A.card ≤ b ∧ (∀ e ∈ A, e ∈ G.edgeSet) ∧
        ∀ T, G.IsNClique 3 T → Forces G D d (triangleEdges G T) →
          ¬ Disjoint (triangleEdges G T) (S ∪ A)

theorem Safe.mono (hs : Safe G D d S) (hsub : S ⊆ X) : Safe G D d X := by
  have hle : D \ X ⊆ D \ S := by
    intro e he
    obtain ⟨he,hf⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun h => hf (hsub h)⟩
  have hh (e f : Sym2 V) (h : Contact G D d X e f) : Contact G D d S e f :=
    ⟨hle h.1, hle h.2.1,h.2.2⟩
  exact ⟨fun e hn => hs.avoid e (fun h => hn (hsub h)),
    fun _ _ _ he hf hg => hs.noTriangle _ _ _ (hle he) (hle hf) (hle hg),
    fun _ _ _ _ hd ha hb hc => hs.noCycle _ _ _ _ hd (hh _ _ ha) (hh _ _ hb) (hh _ _ hc),
    fun _ _ _ _ hd ha hb => hs.bridge _ _ _ _ hd (hh _ _ ha) (hh _ _ hb)⟩

theorem Safe.forced_mem (hs : Safe G D d S) (hf : f ∉ S)
    (hh : Forces G D d {e,f}) : e ∈ D := by
  obtain ⟨P,hp,hn⟩ := hs.avoid f hf
  obtain ⟨g,hg,hg'⟩ := Finset.not_disjoint_iff.mp (hh P hp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg'
  rcases hg' with rfl|rfl
  · exact hp.2.2 hg
  exact False.elim (hn hg)

section Global
variable {L : Finset I} {Dom : I → Finset (Sym2 V)} {rank cost : I → ℕ}
  {i j : I}

/-- Oversized packing at i and a replacement at j, each reusing only
edges freed by the other, contradict the maximum packing size. -/
theorem borrow_contradiction (hk : PackingNumber G k)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (Dom i) (Dom j))
    (hsum : (∑ i ∈ L,rank i) = k)
    (hex : ∀ i ∈ L, ∃ P, Fits G (Dom i) (rank i) P)
    (hi : i ∈ L) (hj : j ∈ L) (hne : j ≠ i)
    (hx : X ⊆ Dom j) (hy : Y ⊆ Dom i)
    (hra : Raises G (Dom i) (rank i) X Y)
    (hrb : Replace G (Dom j) (rank j) Y X) : False := by
  obtain ⟨P,⟨hp,hp',hps⟩,hpy⟩ := hra
  obtain ⟨Q,⟨hq,hq',hqs⟩,hqx⟩ := hrb
  have hpq : Disjoint (edges G P) (edges G Q) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    rcases Finset.mem_union.mp (hps he) with hu|hu
    · rcases Finset.mem_union.mp (hqs hf) with hv|hv
      · exact Finset.disjoint_left.mp (hd i hi j hj hne.symm) hu hv
      · exact Finset.disjoint_left.mp hpy he hv
    exact Finset.disjoint_left.mp hqx hf hu
  have hh : j ∈ L.erase i := Finset.mem_erase.mpr ⟨hne,hj⟩
  have hle : k < (∑ t ∈ (L.erase i).erase j,rank t) + (P ∪ Q).card := by
    rw [Finset.card_union_of_disjoint (hp.disjoint_of_edges hpq)]
    have h₁ := Finset.sum_erase_add _ rank hi
    have h₂ := Finset.sum_erase_add _ rank hh
    omega
  have sub : (L.erase i).erase j ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hsmall : edges G (P ∪ Q) ⊆ Dom i ∪ Dom j := by
    rw [edges_union]
    refine Finset.union_subset (hps.trans (Finset.union_subset_union (Finset.Subset.refl _) hx)) ?_
    rw [Finset.union_comm]
    exact hqs.trans (Finset.union_subset_union (Finset.Subset.refl _) hy)
  -- The untouched regions still have a full option each.
  obtain ⟨l,hl,hforced⟩ := regional_obstruction hk (fun _ h₁ _ h₂ => hd _ (sub h₁) _ (sub h₂))
    (hp.union hq hpq) hle
  exact False.elim (by
    have hj' := (Finset.mem_erase.mp hl).1
    have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hdis := Finset.disjoint_union_right.mpr
      ⟨hd _ (sub hl) _ hi hi',hd _ (sub hl) _ hj hj'⟩
    obtain ⟨R,hR⟩ := hex l (sub hl)
    exact hforced R hR.1 hR.2.1 hR.2.2 (Disjoint.mono hR.2.2 hsmall hdis))

theorem forced_contact (hk : PackingNumber G k)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (Dom i) (Dom j))
    (hsum : (∑ i ∈ L,rank i) = k) (hsafe : ∀ i ∈ L, Safe G (Dom i) (rank i) S)
    (hi : i ∈ L) (he : Available G S e) (hf : Available G S f)
    (hra : Raises G (Dom i) (rank i) {e,f} Y) :
    ∃ j ∈ L, j ≠ i ∧ Contact G (Dom j) (rank j) S e f := by
  obtain ⟨Q,⟨hq,hq',hsub⟩,_⟩ := hra
  obtain ⟨j,hj,hne,hh⟩ := forced_other_region hk hd hsum hi hq (by omega) hsub
  have hforce : Forces G (Dom j) (rank j) {e,f} := fun P h => hh P h.1 h.2.1 h.2.2
  have hrev : Forces G (Dom j) (rank j) {f,e} := by
    rw [Finset.pair_comm]; exact hforce
  exact ⟨j,hj,hne,Finset.mem_sdiff.mpr ⟨(hsafe _ hj).forced_mem hf.2 hforce,he.2⟩,
    Finset.mem_sdiff.mpr ⟨(hsafe _ hj).forced_mem he.2 hrev,hf.2⟩,hforce⟩

theorem all_barriers (hk : PackingNumber G k)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (Dom i) (Dom j))
    (hsum : (∑ i ∈ L,rank i) = k) (hsafe : ∀ i ∈ L, Safe G (Dom i) (rank i) S)
    (hex : ∀ i ∈ L, ∃ P, Fits G (Dom i) (rank i) P)
    (hi : i ∈ L) : Barrier G (Dom i) (rank i) S := by
  have same {j l : I} (hj : j ∈ L) (hl : l ∈ L) {e : Sym2 V}
      (he : e ∈ Dom j \ S) (hf : e ∈ Dom l \ S) : l = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hd l hl j hj hn)
      (Finset.mem_sdiff.mp hf).1 (Finset.mem_sdiff.mp he).1
  constructor
  · intro e he hra
    obtain ⟨Q,⟨hq,hq',hsub⟩,_⟩ := hra
    obtain ⟨j,hj,_,hh⟩ := forced_other_region hk hd hsum hi hq (by omega) hsub
    obtain ⟨P,hp,hn⟩ := (hsafe _ hj).avoid e he.2
    exact hh _ hp.1 hp.2.1 hp.2.2 (by simpa using hn)
  · intro a x y he hf hg h₁ h₂
    obtain ⟨j,hj,_,hj₁⟩ := forced_contact hk hd hsum hsafe hi he hf h₁
    obtain ⟨l,hl,_,hl₁⟩ := forced_contact hk hd hsum hsafe hi hf hg h₂
    have hsame := same hj hl hj₁.2.1 hl₁.1
    subst l
    exact (hsafe _ hj).noTriangle a x y hj₁.1 hj₁.2.1 hl₁.2.1
  · intro a x y z hn he hf hg hh h₁ h₂ h₃
    obtain ⟨j,hj,_,hj₁⟩ := forced_contact hk hd hsum hsafe hi he hf h₁
    obtain ⟨l,hl,_,hl₁⟩ := forced_contact hk hd hsum hsafe hi hf hg h₂
    have hsame := same hj hl hj₁.2.1 hl₁.1
    subst l
    obtain ⟨r,hr,_,hr₁⟩ := forced_contact hk hd hsum hsafe hi hg hh h₃
    have hsame := same hj hr hl₁.2.1 hr₁.1
    subst r
    exact (hsafe _ hj).noCycle a x y z hn hj₁ hl₁ hr₁
  · intro a x y z hn he hf hg hb hbg h₁ h₂
    obtain ⟨j,hj,hne,hj₁⟩ := forced_contact hk hd hsum hsafe hi he hf h₁
    obtain ⟨l,hl,_,hl₁⟩ := forced_contact hk hd hsum hsafe hi hf hg h₂
    have hsame := same hj hl hj₁.2.1 hl₁.1
    subst l
    have hnot := Finset.disjoint_left.mp (hd i hi j hj hne.symm) hb
    have hrep := (hsafe _ hj).bridge a x y z hn hj₁ hl₁ hbg hnot
    exact borrow_contradiction hk hd hsum hex hi hj hne
      (Finset.insert_subset (Finset.mem_sdiff.mp hl₁.1).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hl₁.2.1).1))
      (Finset.singleton_subset_iff.mpr hb) h₂ hrep

theorem cover_of_affordable (hk : PackingNumber G k) (htau : CoverNumber G tau)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (Dom i) (Dom j))
    (hsum : (∑ i ∈ L,rank i) = k)
    (hex : ∀ i ∈ L, ∃ P, Fits G (Dom i) (rank i) P)
    (ha : ∀ i ∈ L, Affordable G (Dom i) (rank i) (cost i)) :
    tau ≤ ∑ i ∈ L,cost i := by
  unfold Affordable at ha
  choose! F hf hs hrun using ha
  let B := L.biUnion F
  have sub (i : I) (hi : i ∈ L) : F i ⊆ B := fun _ he => Finset.mem_biUnion.mpr ⟨i,hi,he⟩
  have hsafe (i : I) (hi : i ∈ L) := (hs i hi).mono (sub i hi)
  have haux (i : I) (hi : i ∈ L) :=
    hrun i hi B (sub i hi) (all_barriers hk hd hsum hsafe hex hi)
  choose! A hcost hg hhit using haux
  have hcover : Cover G (B ∪ L.biUnion A) := by
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
        exact hf i hi e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      exact hg i hi e he
    intro T ht
    obtain ⟨i,hi,hf⟩ := anchored hk hd hsum ht
    obtain ⟨e,he,hg⟩ := Finset.not_disjoint_iff.mp
      (hhit i hi T ht (fun P hp => hf _ hp.1 hp.2.1 hp.2.2))
    refine ⟨e,?_,(mem_triangleEdges.mp he).2⟩
    rcases Finset.mem_union.mp hg with hg|hg
    · exact Finset.mem_union_left _ hg
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hi,hg⟩)
  calc
    _ ≤ (B ∪ L.biUnion A).card := htau.2 _ hcover
    _ ≤ B.card + (L.biUnion A).card := Finset.card_union_le _ _
    _ ≤ (∑ i ∈ L,(F i).card) + ∑ i ∈ L,(A i).card :=
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ ∑ i ∈ L,cost i := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hcost

end Global

#print axioms borrow_contradiction
#print axioms forced_contact
#print axioms all_barriers
#print axioms cover_of_affordable

end Tuza
