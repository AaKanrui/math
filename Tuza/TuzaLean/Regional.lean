import TuzaLean.Six

/-!
# Regional covering theorem on actual graph triangles

`Outer.cover_links` proves Vuong, Lemma 2.3. `Outer.cover_doubles` is the
six-face extension: each extra packed triangle on two new paired roots
buys one more edge of cover. No optimality of the outer pages, sources
or extra triangles is assumed.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T R S U F H : Finset V}
  {O A C P Q B : Finset (Finset V)} {tau : ℕ}

/-- Rank-many roots give the default full option at every index. -/
theorem Outer.domain_option (h : Outer G O A) (T : Finset V) :
    ∃ P, Fits G (domain G O A T) (rankOf G O T) P := by
  refine ⟨touched G O {T}, h.roots.of_subset touched_subset,rfl,?_⟩
  intro e he
  obtain ⟨R,hr,hg⟩ := mem_edges.mp he
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨R,hr,Finset.mem_union_left _ hg⟩)

theorem Outer.page_avoids (h : Outer G O A)
    (hr : R ∈ O) (hs : S ∈ O) (hn : R ≠ S) (hf : F ∈ A)
    (hm : Meet G R F) : ¬ Meet G F S :=
  fun hfs => hn ((h.blue F hf).unique h.roots hr hs hm hfs.symm)

theorem Outer.solo (h : Outer G O A) (ho : T ∈ O) (hn : T ∉ C) :
    Affordable G (domain G O A T) (rankOf G O T) (budget G O A C T) := by
  rw [domain_root h ho, budget, if_neg hn, rankOf,touched_single_in h.roots ho,
    Finset.card_singleton]
  by_cases hp : T ∈ touched G O A
  · obtain ⟨F,hf,hm,hne,he⟩ := domain_paired h hp
    rw [if_pos hp,he]
    exact afford_two (h.roots.1 _ ho) (h.pages.1 _ hf) hne.symm hm
  rw [if_neg hp,domain_unpaired ho hp]
  exact afford_alone (h.roots.1 _ ho)

theorem Centres.four (hc : Centres G O A C 2) (h : Outer G O A) (ht : T ∈ C)
    (hr : R ∈ touched G O {T}) (hp : R ∈ touched G O A)
    (hu : U ∈ touched G O {T}) (hn : U ∉ touched G O A)
    (he : touched G O {T} = {R,U}) :
    Affordable G (domain G O A T) (rankOf G O T) (budget G O A C T) := by
  have hR := touched_subset hr
  have hU := touched_subset hu
  have hru : R ≠ U := by rintro rfl; contradiction
  obtain ⟨F,hf,hm,_,hdom⟩ := domain_paired h hp
  have hchain : Chain G F R T U :=
    ⟨h.pages.1 _ hf,h.roots.1 _ hR,hc.pack.1 _ ht,h.roots.1 _ hU,
      fun heq => hc.not_root h ht (heq ▸ hR),hm,
      (mem_touch_single.mp hr).2,(mem_touch_single.mp hu).2.symm,
      Packing.nonmeeting hc.disj hf ht,fun m => m (h.roots.edges_disjoint hR hU hru),
      h.page_avoids hR hU hru hf hm⟩
  have hd : domain G O A T = edges G {F,R,T,U} := by
    rw [domain,he,Finset.biUnion_insert,Finset.singleton_biUnion,hdom,
      domain_unpaired hU hn,edges_insert,edges_insert,edges_insert,edges_singleton]
    ac_rfl
  rw [hd,budget,if_pos ht,rankOf,he,Finset.card_pair hru]
  exact hchain.affordable

theorem Centres.six (hc : Centres G O A C 2) (h : Outer G O A) (ht : T ∈ C)
    (hr : R ∈ touched G O {T}) (hp : R ∈ touched G O A)
    (hs : S ∈ touched G O {T}) (hp' : S ∈ touched G O A) (hrs : R ≠ S)
    (hu : U ∈ touched G O {T}) (hn : U ∉ touched G O A)
    (he : touched G O {T} = {R,S,U}) :
    Affordable G (domain G O A T) (rankOf G O T) (budget G O A C T) := by
  have hR := touched_subset hr
  have hS := touched_subset hs
  have hU := touched_subset hu
  have hru : R ≠ U := by rintro rfl; contradiction
  have hsu : S ≠ U := by rintro rfl; contradiction
  obtain ⟨F,hf,hm,_,hdom⟩ := domain_paired h hp
  obtain ⟨H,hh,hm',_,hdom'⟩ := domain_paired h hp'
  have hfh : F ≠ H := by
    rintro rfl
    exact hrs ((h.blue _ hf).unique h.roots hR hS hm hm')
  have hw : Wings G T R S U F H :=
    ⟨hc.pack.1 _ ht,h.roots.1 _ hR,h.roots.1 _ hS,h.roots.1 _ hU,h.pages.1 _ hf,
      h.pages.1 _ hh,hm,hm',(mem_touch_single.mp hr).2.symm,(mem_touch_single.mp hs).2.symm,
      (mem_touch_single.mp hu).2.symm,fun heq => hc.not_root h ht (heq.symm ▸ hR),
      fun m => m (h.roots.edges_disjoint hR hS hrs),
      fun m => m (h.roots.edges_disjoint hR hU hru),
      fun m => m (h.roots.edges_disjoint hS hU hsu),
      Packing.nonmeeting hc.disj hf ht,Packing.nonmeeting hc.disj hh ht,
      h.page_avoids hR hS hrs hf hm,h.page_avoids hS hR hrs.symm hh hm',
      h.page_avoids hR hU hru hf hm,h.page_avoids hS hU hsu hh hm',
      fun m => m (h.pages.edges_disjoint hf hh hfh)⟩
  have hd : domain G O A T = edges G {R,S,U,T,F,H} := by
    rw [domain,he,Finset.biUnion_insert,Finset.biUnion_insert,Finset.singleton_biUnion,
      hdom,hdom',domain_unpaired hU hn,edges_insert,edges_insert,edges_insert,
      edges_insert,edges_insert,edges_singleton]
    ac_rfl
  have hcard : (touched G O {T}).card = 3 :=
    Finset.card_eq_three.mpr ⟨R,S,U,hrs,hru,hsu,he⟩
  rw [hd,budget,if_pos ht,rankOf,hcard]
  exact hw.affordable

theorem Centres.affordable (hc : Centres G O A C 2) (h : Outer G O A)
    (ht : T ∈ leaders G O C) :
    Affordable G (domain G O A T) (rankOf G O T) (budget G O A C T) := by
  by_cases ht' : T ∈ C
  · obtain ⟨U,hu⟩ := Finset.card_eq_one.mp (hc.depth T ht')
    have hum : U ∈ touched G O {T} \ touched G O A := by rw [hu]; simp
    obtain ⟨hum,hn⟩ := Finset.mem_sdiff.mp hum
    have hfull := Finset.sdiff_union_inter (touched G O {T}) (touched G O A)
    obtain ⟨hlo,hhi⟩ := hc.degree T ht'
    by_cases h₁ : (touched G O {T} ∩ touched G O A).card = 1
    · obtain ⟨R,hr⟩ := Finset.card_eq_one.mp h₁
      have hrm : R ∈ touched G O {T} ∩ touched G O A := by rw [hr]; simp
      obtain ⟨hrm,hp⟩ := Finset.mem_inter.mp hrm
      apply hc.four h ht' hrm hp hum hn
      rw [hu,hr] at hfull
      rw [← hfull]; ext; simp; tauto
    obtain ⟨R,S,hrs,hr⟩ := Finset.card_eq_two.mp
      (show (touched G O {T} ∩ touched G O A).card = 2 from by omega)
    have hrm : R ∈ touched G O {T} ∩ touched G O A := by rw [hr]; simp
    have hsm : S ∈ touched G O {T} ∩ touched G O A := by rw [hr]; simp
    obtain ⟨hrm,hp⟩ := Finset.mem_inter.mp hrm
    obtain ⟨hsm,hp'⟩ := Finset.mem_inter.mp hsm
    apply hc.six h ht' hrm hp hsm hp' hrs hum hn
    rw [hu,hr] at hfull
    rw [← hfull]; ext; simp; tauto
  exact h.solo (leaders_root ht ht').1 ht'

theorem Centres.cover (hc : Centres G O A C 2) (h : Outer G O A)
    (htau : CoverNumber G tau) : tau + A.card + C.card ≤ 3 * O.card := by
  have hk : PackingNumber G O.card := ⟨⟨O,h.roots,rfl⟩,h.max⟩
  have hcover := cover_of_affordable (L := leaders G O C)
    (Dom := domain G O A) (rank := rankOf G O) (cost := budget G O A C) hk htau
    (fun _ ht _ hu => hc.disjoint_domains h ht hu) (hc.sum_rank h)
    (fun T _ => h.domain_option T) (fun _ ht => hc.affordable h ht)
  have hsum := hc.sum_budget h
  omega

/-- Vuong 2.3 under the original, non-lexicographic hypotheses. -/
theorem Outer.cover_links (h : Outer G O A) (htau : CoverNumber G tau)
    (hQ : Packing G Q) (hd : Disjoint (edges G A) (edges G Q))
    (hb : ∀ T ∈ Q, TwoBlue G O T) :
    tau + A.card + (touched G (touched G O A) Q).card ≤ 3 * O.card := by
  obtain ⟨C,_,hc,he⟩ := h.choose_links hQ hd hb
  have hc' : Centres G O A C 2 :=
    ⟨hc.pack,hc.disj,hc.depth,
      fun T ht => ⟨(hc.degree T ht).1,(hc.degree T ht).2.trans (by decide)⟩,hc.separate⟩
  rw [← he]
  exact hc'.cover h htau

/-- Song's six-face extension (D1). The double contacts need not be
assumed all-blue: touching two paired roots forces the third root. -/
theorem Outer.cover_doubles (h : Outer G O A) (htau : CoverNumber G tau)
    (hQ : Packing G Q) (hd : Disjoint (edges G A) (edges G Q))
    (hb : ∀ T ∈ Q, TwoBlue G O T) (hB : Packing G B)
    (hdb : Disjoint (edges G A) (edges G B)) (hqb : Disjoint (edges G Q) (edges G B))
    (hcard : ∀ T ∈ B, (touched G O {T} ∩ touched G O A).card = 2)
    (hnew : ∀ R ∈ touched G O A, ∀ T ∈ Q, ∀ U ∈ B, Meet G R T → ¬ Meet G R U)
    (hsep : ∀ R ∈ touched G O A, ∀ T ∈ B, ∀ U ∈ B, Meet G R T → Meet G R U → T = U) :
    tau + A.card + (touched G (touched G O A) Q).card + B.card ≤ 3 * O.card := by
  obtain ⟨C,hsub,hc,he⟩ := h.choose_links hQ hd hb
  have hcb : Disjoint (edges G C) (edges G B) := Disjoint.mono_left (edges_mono hsub) hqb
  have hh := (h.add_doubles hc hB hdb hcb hcard
    (fun R hr T ht => hnew R hr T (hsub ht)) hsep).cover h htau
  rw [Finset.card_union_of_disjoint (hc.pack.disjoint_of_edges hcb),he] at hh
  omega

#print axioms Centres.cover
#print axioms Outer.cover_links
#print axioms Outer.cover_doubles

end Tuza
