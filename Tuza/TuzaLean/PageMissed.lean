import TuzaLean.PagePlan

noncomputable section
namespace Tuza.PagePlan
open scoped Classical BigOperators
variable {V : Type*} {G : SimpleGraph V} {O A P S H : Finset (Finset V)}
  {Q T U J : Finset V}
variable (F : PagePlan G O A P S H)

theorem gate_pair_eq (h : Optimal G O A P) (hQ : Q ∈ S ∪ H) :
    bluePart G O Q = {s(F.a Q,F.z Q),s(F.b Q,F.z Q)} := by
  obtain ⟨hQP,hQB⟩ := Finset.mem_filter.mp (F.mem_source hQ)
  have ht := h.pack.1 _ hQP
  have ht' : G.IsNClique 3 {F.a Q,F.b Q,F.z Q} :=
    Eq.mp (congrArg (G.IsNClique 3) (F.form Q hQ)) ht
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp ht'
  have hazQ : s(F.a Q,F.z Q) ∈ triangleEdges G Q :=
    Eq.mpr (congrArg (fun T => s(F.a Q,F.z Q) ∈ triangleEdges G T) (F.form Q hQ))
      (mem_pair_edges.mpr ⟨haz,by simp,by simp⟩)
  have hbzQ : s(F.b Q,F.z Q) ∈ triangleEdges G Q :=
    Eq.mpr (congrArg (fun T => s(F.b Q,F.z Q) ∈ triangleEdges G T) (F.form Q hQ))
      (mem_pair_edges.mpr ⟨hbz,by simp,by simp⟩)
  have haB := OneRed.side_blue ht hQB (F.baseRed Q hQ) hazQ
    (by simp [Sym2.eq_iff,hab.ne,hbz.ne.symm])
  have hbB := OneRed.side_blue ht hQB (F.baseRed Q hQ) hbzQ
    (by simp [Sym2.eq_iff,hab.ne.symm,haz.ne.symm,hbz.ne.symm])
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [bluePart,Finset.insert_subset_iff,hazQ,hbzQ,haB,hbB]
  · change (bluePart G O Q).card = 2 at hQB
    rw [hQB,Finset.card_pair]
    simp [Sym2.eq_iff,hab.ne,haz.ne,hbz.ne]

/-- A missed triangle avoids outer pages and meets only omitted gates.
Build its actual oriented pool, with the same fixed sets as the page plan. -/
theorem pool_of_missed {L : Finset (Finset V)} (h : Optimal G O A P)
    (hj : G.IsNClique 3 J)
    (hM : Disjoint (triangleEdges G J)
      (pageCandidate G O A P S H F.oppositeEdges F.initialPatch L)) :
    ∃ (R : Finset (Finset V)) (K : ApexPool G O A P J R),
      Disjoint (triangleEdges G J) (edges G A) ∧
      Disjoint (triangleEdges G J) (edges G (P \ R)) ∧
      (∀ Q ∈ R, Q ∈ S ∪ ((H \ F.initialPatch) \ L)) ∧
      (∀ Q ∈ R, K.head Q = F.z Q ∧ K.opts Q = F.opts Q ∧
        (K.tail Q = F.a Q ∧ K.far Q = F.b Q ∨ K.tail Q = F.b Q ∧ K.far Q = F.a Q)) ∧
      (∀ Q ∈ R, s(K.tail Q,K.far Q) ∉ triangleEdges G J) := by
  let R := touched G P {J}
  have hrest : Disjoint (triangleEdges G J) (edges G (P \ R)) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨Q,hQ,hQe⟩ := mem_edges.mp he'
    obtain ⟨hQP,hNR⟩ := Finset.mem_sdiff.mp hQ
    exact hNR (mem_touched.mpr ⟨hQP,by
      rw [edges_singleton]
      exact fun hd => Finset.disjoint_left.mp hd hQe he⟩)
  have hgA : Disjoint (edges G A) (sourceGates G O (S ∪ H)) := by
    refine Finset.disjoint_left.mpr fun e hA he => ?_
    obtain ⟨Q,hQ,hE⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_left.mp h.avoid hA
      (mem_edges.mpr ⟨_,(Finset.mem_filter.mp (F.mem_source hQ)).1,(Finset.mem_inter.mp hE).1⟩)
  have ha : Disjoint (triangleEdges G J) (edges G A) := by
    refine Finset.disjoint_left.mpr fun e hJ he => ?_
    have heK : e ∈ edges G (A ∪ P) := edges_mono Finset.subset_union_left he
    have hc : e ∈ F.core :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heK,Finset.disjoint_left.mp hgA he⟩)
    exact Finset.disjoint_left.mp hM hJ (Finset.mem_union_left _ hc)
  have hG : ∀ Q ∈ P, ∀ e ∈ triangleEdges G Q, e ∈ triangleEdges G J →
      Q ∈ S ∪ H ∧ e ∈ bluePart G O Q := by
    intro Q hQ e he hJe
    have heK : e ∈ edges G (A ∪ P) := mem_edges.mpr ⟨_,Finset.mem_union_right _ hQ,he⟩
    have hgate : e ∈ sourceGates G O (S ∪ H) := by
      by_contra hn
      have hc : e ∈ F.core := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heK,hn⟩)
      exact Finset.disjoint_left.mp hM hJe (Finset.mem_union_left _ hc)
    obtain ⟨U,hU,heU⟩ := Finset.mem_biUnion.mp hgate
    have hQP := (Finset.mem_filter.mp (F.mem_source hU)).1
    have heq : Q = U := by
      by_contra hn
      exact Finset.disjoint_left.mp (h.pack.edges_disjoint hQ hQP hn) he
        (Finset.mem_inter.mp heU).1
    exact heq.symm ▸ And.intro hU heU
  have hInteract : ∀ Q ∈ R, ∃ e ∈ bluePart G O Q, e ∈ triangleEdges G J := by
    intro Q hQ
    obtain ⟨hP,hM⟩ := mem_touched.mp hQ
    rw [edges_singleton] at hM
    obtain ⟨e,he,hJe⟩ := Finset.not_disjoint_iff.mp hM
    exact ⟨e,(hG Q hP e he hJe).2,hJe⟩
  have hRQ : ∀ Q ∈ R, Q ∈ S ∪ H := by
    intro Q hQ
    obtain ⟨e,he,hJe⟩ := hInteract Q hQ
    exact (hG Q (mem_touched.mp hQ).1 e (Finset.mem_inter.mp he).1 hJe).1
  have hRtargets : ∀ Q ∈ R, Q ∈ S ∪ ((H \ F.initialPatch) \ L) := by
    intro Q hQ
    obtain ⟨e,he,hJe⟩ := hInteract Q hQ
    have hn : Q ∉ F.initialPatch ∪ L := fun hf =>
      Finset.disjoint_left.mp hM hJe
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q,hf,he⟩))
    rcases Finset.mem_union.mp (hRQ Q hQ) with hS|hH
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hH,fun he => hn (Finset.mem_union_left _ he)⟩,
          fun he => hn (Finset.mem_union_right _ he)⟩)
  let a := fun Q => if s(F.a Q,F.z Q) ∈ triangleEdges G J then F.a Q else F.b Q
  let b := fun Q => if s(F.a Q,F.z Q) ∈ triangleEdges G J then F.b Q else F.a Q
  have hSame : ∀ Q, (a Q = F.a Q ∧ b Q = F.b Q) ∨ (a Q = F.b Q ∧ b Q = F.a Q) := by
    intro Q
    by_cases hQ : s(F.a Q,F.z Q) ∈ triangleEdges G J <;> simp [a,b,hQ]
  have hgate : ∀ Q ∈ R, s(a Q,F.z Q) ∈ triangleEdges G J := by
    intro Q hQ
    obtain ⟨e,he,hJ⟩ := hInteract Q hQ
    rw [F.gate_pair_eq h (hRQ Q hQ)] at he
    by_cases hb : s(F.a Q,F.z Q) ∈ triangleEdges G J
    · simpa [a,hb] using hb
    · rcases Finset.mem_insert.mp he with rfl|he
      · exact (hb hJ).elim
      · exact (by simpa [a,hb,Finset.mem_singleton.mp he] using hJ)
  have hForm : ∀ Q ∈ R, Q = {a Q,b Q,F.z Q} := by
    intro Q hQ
    rcases hSame Q with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa [h₁,h₂] using F.form Q (hRQ Q hQ)
    · rw [h₁,h₂]
      exact (F.form Q (hRQ Q hQ)).trans (by ext; simp; tauto)
  have hr : ∀ Q ∈ R, s(a Q,b Q) ∈ redPart G O Q := by
    intro Q hQ
    rcases hSame Q with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa [h₁,h₂] using F.baseRed Q (hRQ Q hQ)
    · rw [h₁,h₂,Sym2.eq_swap]
      exact F.baseRed Q (hRQ Q hQ)
  have hf : ∀ Q ∈ R, ∀ x ∈ F.opts Q, FreePage G O A P Q {a Q,b Q,x} := by
    intro Q hQ x hx
    rcases hSame Q with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa [h₁,h₂] using F.free Q (hRQ Q hQ) x hx
    · rw [h₁,h₂,show ({F.b Q,F.a Q,x} : Finset V) = {F.a Q,F.b Q,x} by ext; simp; tauto]
      exact F.free Q (hRQ Q hQ) x hx
  let K : ApexPool G O A P J R := ⟨a,b,F.z,F.opts,hj,
    fun Q hQ => F.mem_source (hRQ Q hQ),hForm,hgate,hr,hf⟩
  refine ⟨R,K,ha,hrest,hRtargets,fun Q hQ => ⟨rfl,rfl,hSame Q⟩,?_⟩
  intro Q hQ hJ
  change s(a Q,b Q) ∈ triangleEdges G J at hJ
  have hR := hr Q hQ
  have hBlue := (hG Q (mem_touched.mp hQ).1 _ (Finset.mem_sdiff.mp hR).1 hJ).2
  exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_inter.mp hBlue).2


variable {L : Finset (Finset V)}

/-- The fixed candidate after reciprocal-pair patching covers every triangle.
The only external premise besides the representative property is disjoint sides
of the chosen single pages; greedy singleton grouping supplies that property. -/
theorem candidate_covers (h : Optimal G O A P)
    (hRep : ∀ Q ∈ H \ F.initialPatch, ∀ U ∈ H \ F.initialPatch,
      F.reciprocal Q U → Q ∈ L ∨ U ∈ L)
    (hSides : ∀ Q ∈ S, ∀ U ∈ S, Q ≠ U →
      Disjoint (singleSides G O A P Q) (singleSides G O A P U)) :
    Cover G (pageCandidate G O A P S H F.oppositeEdges F.initialPatch L) := by
  let C := pageCandidate G O A P S H F.oppositeEdges F.initialPatch L
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he|he
    · rcases Finset.mem_union.mp he with he|he
      · exact edges_graph (Finset.mem_sdiff.mp he).1
      · obtain ⟨Q,_,he⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp he).2
    · exact gates_graph _ he
  · intro J hj
    by_contra! hn
    have hm : Disjoint (triangleEdges G J) C := Finset.disjoint_left.mpr fun e he hC =>
      hn e hC (mem_triangleEdges.mp he).2
    obtain ⟨R,K,hA,hRest,hR,hl,hbaseN⟩ := F.pool_of_missed h hj hm
    have hQin : ∀ Q ∈ R, Q ∈ S ∪ H := by
      intro Q hQ
      rcases Finset.mem_union.mp (hR Q hQ) with qs|qh
      · exact Finset.mem_union_left _ qs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp qh).1).1
    have hlabel : ∀ Q ∈ R, ({K.tail Q,K.far Q} : Finset V) = {F.a Q,F.b Q} := by
      intro Q hQ
      rcases (hl Q hQ).2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,Finset.pair_comm]
    have hSz : ∀ Q ∈ R, (K.opts Q).card = 1 ∨ (K.opts Q).card = 2 := by
      intro Q hQ
      rw [(hl Q hQ).2.1]
      exact (Finset.mem_union.mp (hQin Q hQ)).elim
        (fun hq => Or.inl (F.single_card Q hq)) (fun hq => Or.inr (F.repeated_card Q hq))
    have hSingle : ∀ Q ∈ R, (K.opts Q).card = 1 → Q ∈ S := by
      intro Q hQ he
      rcases Finset.mem_union.mp (hQin Q hQ) with hS|hH
      · exact hS
      · rw [(hl Q hQ).2.1,F.repeated_card Q hH] at he
        contradiction
    have hRepeat : ∀ Q ∈ R, (K.opts Q).card = 2 → Q ∈ ((H \ F.initialPatch) \ L) := by
      intro Q hQ he
      rcases Finset.mem_union.mp (hR Q hQ) with hS|hH
      · rw [(hl Q hQ).2.1,F.single_card Q hS] at he
        contradiction
      · exact hH
    have hChosenSides : ∀ Q ∈ R, Q ∈ S → ∀ x ∈ K.opts Q,
        singleSides G O A P Q = {s(K.tail Q,x),s(K.far Q,x)} := by
      intro Q hQ hs x hx
      have hf := K.free Q hQ x hx
      unfold singleSides
      rw [chosenPage_unique (F.hs hs) hf]
      exact hf.bluePart_eq_sides (K.baseRed Q hQ)
    have hSingKeep : ∀ Q ∈ R, (K.opts Q).card = 1 → K.usable Q = K.opts Q := by
      intro Q hQ hcard
      apply K.singleton_apex_kept hQ
      intro x hx hJe
      have hEq := (hl Q hQ).1
      have hOpp : s(K.head Q,x) ∈ F.oppositeEdges := by
        rw [hEq]
        refine Finset.mem_biUnion.mpr ⟨Q,hSingle Q hQ hcard,Finset.mem_filter.mpr ?_⟩
        exact ⟨Finset.mem_image.mpr ⟨x,(hl Q hQ).2.1 ▸ hx,rfl⟩,
          hEq ▸ (mem_triangleEdges.mp hJe).1⟩
      exact Finset.disjoint_left.mp hm hJe
        (Finset.mem_union_left _ (Finset.mem_union_right _ hOpp))
    have hTailSing : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → K.tail Q = K.tail U →
        (K.opts Q).card = 1 → (K.opts U).card = 1 → Disjoint (K.opts Q) (K.opts U) := by
      intro Q hQ U hU hne hTail hqc huc
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      have hd := hSides Q (hSingle Q hQ hqc) U (hSingle U hU huc) hne
      rw [hChosenSides Q hQ (hSingle Q hQ hqc) x hx,
        hChosenSides U hU (hSingle U hU huc) x hy,hTail] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hBlock : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → K.head Q = K.head U →
        (K.opts Q).card = 2 → (K.opts U).card = 2 →
        ¬ (K.usable Q = {K.far U} ∧ K.usable U = {K.far Q}) := by
      intro Q hQ U hU hne hHead hqc huc ⟨hqF,huF⟩
      have hqOpts := (hl Q hQ).2.1.symm.trans
        ((K.forced_opts_from_common_head h hQ hU hne hHead hqc hqF).trans (hlabel U hU))
      have huOpts := (hl U hU).2.1.symm.trans
        ((K.forced_opts_from_common_head h hU hQ hne.symm hHead.symm huc huF).trans (hlabel Q hQ))
      have hRecip : F.reciprocal Q U := ⟨hne,
        (hl Q hQ).1.symm.trans (hHead.trans (hl U hU).1),hqOpts,huOpts⟩
      have hQR := Finset.mem_sdiff.mp (hRepeat Q hQ hqc)
      have hUR := Finset.mem_sdiff.mp (hRepeat U hU huc)
      exact (hRep Q hQR.1 U hUR.1 hRecip).elim hQR.2 hUR.2
    have hMixed : ∀ Q ∈ R, ∀ U ∈ R, K.head Q = K.head U →
        Q ∈ S → U ∈ H \ F.initialPatch → K.far U ∉ K.usable Q := by
      intro Q hQ U hU hHead hqs huR hx
      obtain ⟨huH,huN⟩ := Finset.mem_sdiff.mp huR
      have hfar : K.far U = F.b U ∨ K.far U = F.a U :=
        ((hl U hU).2.2).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      have heQ : s(K.head Q,K.far U) ∈ bluePart G O U := by
        rw [F.gate_pair_eq h (Finset.mem_union_right _ huH)]
        rw [hHead,(hl U hU).1,Sym2.eq_swap]
        rcases hfar with he|he <;> simp [he]
      have hxe : K.far U ∈ F.opts Q := (hl Q hQ).2.1 ▸ (Finset.mem_sdiff.mp hx).1
      have hOpp : s(K.head Q,K.far U) ∈ F.oppositeEdges := by
        rw [(hl Q hQ).1]
        refine Finset.mem_biUnion.mpr ⟨Q,hqs,Finset.mem_filter.mpr ?_⟩
        refine ⟨Finset.mem_image.mpr ⟨K.far U,hxe,rfl⟩,?_⟩
        rw [←(hl Q hQ).1]
        exact (mem_triangleEdges.mp (Finset.mem_inter.mp heQ).1).1
      have hCore : s(K.head Q,K.far U) ∈ F.core := Finset.mem_union_right _ hOpp
      exact huN (Finset.mem_filter.mpr ⟨huH,_,heQ,hCore⟩)
    have hHeadSing : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → K.head Q = K.head U →
        ((K.opts Q).card = 1 ∨ (K.opts U).card = 1) →
        K.far U ∉ K.usable Q ∨ K.far Q ∉ K.usable U := by
      intro Q hQ U hU hne hHead hcard
      have both : Q ∈ S → U ∈ S → K.far U ∉ K.usable Q ∨ K.far Q ∉ K.usable U := by
        intro qs us
        by_contra! hmem
        obtain ⟨hx,hy⟩ := hmem
        have hd := hSides Q qs U us hne
        rw [hChosenSides Q hQ qs (K.far U) (Finset.mem_sdiff.mp hx).1,
          hChosenSides U hU us (K.far Q) (Finset.mem_sdiff.mp hy).1] at hd
        have he₁ : s(K.far Q,K.far U) ∈ ({s(K.tail Q,K.far U),s(K.far Q,K.far U)} :
            Finset (Sym2 V)) := by simp
        have he₂ : s(K.far Q,K.far U) ∈ ({s(K.tail U,K.far Q),s(K.far U,K.far Q)} :
            Finset (Sym2 V)) := by rw [Sym2.eq_swap]; simp
        exact Finset.disjoint_left.mp hd he₁ he₂
      rcases hcard with hq|hu
      · have qs := hSingle Q hQ hq
        rcases hSz U hU with hu|hu
        · exact both qs (hSingle U hU hu)
        · exact Or.inl (hMixed Q hQ U hU hHead qs (Finset.mem_sdiff.mp (hRepeat U hU hu)).1)
      · have us := hSingle U hU hu
        rcases hSz Q hQ with hq|hq
        · exact both (hSingle Q hQ hq) us
        · exact Or.inr (hMixed U hU Q hQ hHead.symm us (Finset.mem_sdiff.mp (hRepeat Q hQ hq)).1)
    exact K.no_missed_triangle h hA hRest hbaseN hSz hSingKeep hTailSing hBlock hHeadSing

#print axioms candidate_covers

#print axioms pool_of_missed
end Tuza.PagePlan

