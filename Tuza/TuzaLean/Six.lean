import TuzaLean.Four

/-!
# Classification of the six-face domains

Starting from three distinct roots, the central triangle fixes their
labels up to interchanging the two wings. An apex on either wing can be
new or coincide with exactly one permitted old vertex. The ten local
rows include coincidences between the two new apices.
-/

noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}
  {R S T U F H : Finset V}

structure Wings (G : SimpleGraph V) (T R S U F H : Finset V) : Prop where
  centre : G.IsNClique 3 T
  first : G.IsNClique 3 R
  second : G.IsNClique 3 S
  last : G.IsNClique 3 U
  pageL : G.IsNClique 3 F
  pageR : G.IsNClique 3 H
  left : Meet G R F
  right : Meet G S H
  hit₁ : Meet G T R
  hit₂ : Meet G T S
  hit₃ : Meet G T U
  diff : T ≠ R
  rs : ¬ Meet G R S
  ru : ¬ Meet G R U
  su : ¬ Meet G S U
  ft : ¬ Meet G F T
  ht : ¬ Meet G H T
  fs : ¬ Meet G F S
  hr : ¬ Meet G H R
  fu : ¬ Meet G F U
  hu : ¬ Meet G H U
  fh : ¬ Meet G F H

theorem Wings.all (h : Wings G T R S U F H) :
    ∀ J ∈ ({R,S,U,T,F,H} : Finset (Finset V)), G.IsNClique 3 J := by
  simp [h.centre,h.first,h.second,h.last,h.pageL,h.pageR]

theorem Wings.mirror (h : Wings G T R S U F H) : Wings G T S R U H F :=
  ⟨h.centre,h.second,h.first,h.last,h.pageR,h.pageL,h.right,h.left,h.hit₂,h.hit₁,h.hit₃,
    by rintro rfl; exact h.rs h.hit₁.symm,fun hm => h.rs hm.symm,h.su,h.ru,
    h.ht,h.ft,h.hr,h.fs,h.hu,h.fu,fun hm => h.fh hm.symm⟩

theorem Wings.orient (h : Wings G T R S U F H) :
    ∃ a b c u v, T = {a,b,c} ∧ R = {a,b,u} ∧ S = {a,c,v} ∧ [a,b,c,u,v].Nodup := by
  obtain ⟨a,b,c,u,rfl,rfl,hn⟩ := meet_labels h.centre h.first h.diff h.hit₁
  have hag := (triangle_adj h.first).1
  have hno : s(a,b) ∉ triangleEdges G S := fun he =>
    h.rs (meet_iff.mpr ⟨_,mem_pair_edges.mpr ⟨hag,by simp⟩,he⟩)
  simp at hn
  rcases split_meet h.centre h.second h.hit₂ hno with ⟨v,rfl,hva,hvb,hvc⟩|⟨v,rfl,hva,hvb,hvc⟩
  · have huv : u ≠ v := no_same (a := a) h.first h.rs (by simp) (by simp)
      (by simp) (by simp) hn.1.2.2
    exact ⟨a,b,c,u,v,rfl,rfl,rfl,by simp; grind⟩
  have huv : u ≠ v := no_same (a := b) h.first h.rs (by simp) (by simp)
    (by simp) (by simp) hn.2.1.2
  exact ⟨b,a,c,u,v,Finset.insert_comm ..,Finset.insert_comm ..,rfl,by simp; grind⟩

theorem Wings.roots (h : Wings G T R S U F H) :
    ∃ a b c u v w, T = {a,b,c} ∧ R = {a,b,u} ∧ S = {a,c,v} ∧ U = {b,c,w} ∧
      [a,b,c,u,v,w].Nodup := by
  obtain ⟨a,b,c,u,v,rfl,rfl,rfl,hn⟩ := h.orient
  have hag := (triangle_adj h.first).1
  have hno : s(a,b) ∉ triangleEdges G U := fun he =>
    h.ru (meet_iff.mpr ⟨_,mem_pair_edges.mpr ⟨hag,by simp⟩,he⟩)
  rcases split_meet h.centre h.last h.hit₃ hno with ⟨w,rfl,hwa,hwb,hwc⟩|⟨w,rfl,hwa,hwb,hwc⟩
  · exact False.elim (h.su (meet_on h.second (a := a) (b := c)
      (by simp) (by simp) (by simp) (by simp) (triangle_adj h.second).1.ne))
  have huw : u ≠ w := no_same (a := b) h.first h.ru (by simp) (by simp)
    (by simp) (by simp) (triangle_adj h.first).2.2.ne
  have hvw : v ≠ w := no_same (a := c) h.second h.su (by simp) (by simp)
    (by simp) (by simp) (triangle_adj h.second).2.2.ne
  exact ⟨a,b,c,u,v,w,rfl,rfl,rfl,rfl,by simp at hn ⊢; grind⟩

/-- x can coincide with w on the a-wing, or v on the b-wing, only. -/
theorem Wings.choices (h : Wings G {a,b,c} {a,b,u} {a,c,v} {b,c,w} F H) :
    (∃ x, F = {a,u,x} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u ∧ x ≠ v) ∨
    (∃ x, F = {b,u,x} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u ∧ x ≠ w) := by
  have hag := (triangle_adj h.centre).1
  have hno : s(a,b) ∉ triangleEdges G F := fun he =>
    h.ft (meet_iff.mpr ⟨_,he,mem_pair_edges.mpr ⟨hag,by simp⟩⟩)
  rcases split_meet h.first h.pageL h.left hno with ⟨x,rfl,hxa,hxb,hxu⟩|⟨x,rfl,hxa,hxb,hxu⟩
  · have hxc : x ≠ c := no_same (a := a) h.pageL h.ft (by simp) (by simp)
      (by simp) (by simp) hxa.symm
    have hxv : x ≠ v := no_same (a := a) h.pageL h.fs (by simp) (by simp)
      (by simp) (by simp) hxa.symm
    exact Or.inl ⟨x,rfl,hxa,hxb,hxc,hxu,hxv⟩
  have hxc : x ≠ c := no_same (a := b) h.pageL h.ft (by simp) (by simp)
    (by simp) (by simp) hxb.symm
  have hxw : x ≠ w := no_same (a := b) h.pageL h.fu (by simp) (by simp)
    (by simp) (by simp) hxb.symm
  exact Or.inr ⟨x,rfl,hxa,hxb,hxc,hxu,hxw⟩

theorem Wings.swap (h : Wings G {a,b,c} {a,b,u} {a,c,v} {b,c,w} F H) :
    Wings G {a,c,b} {a,c,v} {a,b,u} {c,b,w} H F := by
  rw [show ({a,c,b} : Finset V) = {a,b,c} by
    rw [show ({c,b} : Finset V) = {b,c} from Finset.pair_comm ..], Finset.insert_comm c b]
  exact h.mirror

theorem wings_swap_domain :
    edges G ({{a,c,v},{a,b,u},{c,b,w},{a,c,b},H,F} : Finset (Finset V)) =
      edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},F,H} := by
  rw [show ({a,c,b} : Finset V) = {a,b,c} by
    rw [show ({c,b} : Finset V) = {b,c} from Finset.pair_comm ..], Finset.insert_comm c b]
  rw [Finset.insert_comm ({a,c,v} : Finset V) {a,b,u},Finset.pair_comm H F]

theorem Wings.aa (h : Wings G {a,b,c} {a,b,u} {a,c,v} {b,c,w} {a,u,x} {a,v,y})
    (hn : [a,b,c,u,v,w].Nodup)
    (hL : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u ∧ x ≠ v)
    (hR : y ≠ a ∧ y ≠ c ∧ y ≠ b ∧ y ≠ v ∧ y ≠ u) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{a,v,y}}) 3 6 := by
  have hxy : x ≠ y := no_same (a := a) h.pageL h.fh (by simp) (by simp)
    (by simp) (by simp) hL.1.symm
  simp at hn
  by_cases hx : x = w
  · subst x
    exact Local.shape_aawx _ _ _ _ _ _ _ (by simp; grind) h.all
  by_cases hy : y = w
  · subst y
    rw [← wings_swap_domain]
    exact Local.shape_aawx _ _ _ _ _ _ _ (by simp; grind) h.swap.all
  exact Local.shape_aaxy _ _ _ _ _ _ _ _ (by simp; grind) h.all

theorem Wings.ac (h : Wings G {a,b,c} {a,b,u} {a,c,v} {b,c,w} {a,u,x} {c,v,y})
    (hn : [a,b,c,u,v,w].Nodup)
    (hL : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u ∧ x ≠ v)
    (hR : y ≠ a ∧ y ≠ c ∧ y ≠ b ∧ y ≠ v ∧ y ≠ w) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,y}}) 3 6 := by
  simp at hn
  by_cases hx : x = w
  · subst x
    by_cases hy : y = u
    · subst y
      exact Local.shape_acwu _ _ _ _ _ _ (by simp; grind) h.all
    exact Local.shape_acwx _ _ _ _ _ _ _ (by simp; grind) h.all
  by_cases hy : y = u
  · subst y
    exact Local.shape_acxu _ _ _ _ _ _ _ (by simp; grind) h.all
  by_cases hxy : x = y
  · subst y
    exact Local.shape_acxx _ _ _ _ _ _ _ (by simp; grind) h.all
  exact Local.shape_acxy _ _ _ _ _ _ _ _ (by simp; grind) h.all

theorem Wings.bc (h : Wings G {a,b,c} {a,b,u} {a,c,v} {b,c,w} {b,u,x} {c,v,y})
    (hn : [a,b,c,u,v,w].Nodup)
    (hL : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ u ∧ x ≠ w)
    (hR : y ≠ a ∧ y ≠ c ∧ y ≠ b ∧ y ≠ v ∧ y ≠ w) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,y}}) 3 6 := by
  simp at hn
  by_cases hx : x = v
  · subst x
    have hy : y ≠ u := by
      rintro rfl
      exact h.fh (meet_on (a := y) (b := v) h.pageL (by simp) (by simp)
        (by simp) (by simp) (triangle_adj h.pageL).2.2.ne)
    exact Local.shape_bcvx _ _ _ _ _ _ _ (by simp; grind) h.all
  by_cases hy : y = u
  · subst y
    rw [← wings_swap_domain]
    exact Local.shape_bcvx _ _ _ _ _ _ _ (by simp; grind) h.swap.all
  by_cases hxy : x = y
  · subst y
    exact Local.shape_bcxx _ _ _ _ _ _ _ (by simp; grind) h.all
  exact Local.shape_bcxy _ _ _ _ _ _ _ _ (by simp; grind) h.all

theorem Wings.affordable (h : Wings G T R S U F H) :
    Affordable G (edges G {R,S,U,T,F,H}) 3 6 := by
  obtain ⟨a,b,c,u,v,w,rfl,rfl,rfl,rfl,hn⟩ := h.roots
  have hl := h.choices
  have hr := h.swap.choices
  rcases hl with ⟨x,rfl,hL⟩|⟨x,rfl,hL⟩ <;> rcases hr with ⟨y,rfl,hR⟩|⟨y,rfl,hR⟩
  · exact h.aa hn hL hR
  · exact h.ac hn hL hR
  · rw [← wings_swap_domain]
    exact h.swap.ac (by simp at hn ⊢; grind) hR hL
  exact h.bc hn hL hR

#print axioms Wings.affordable

end Tuza
