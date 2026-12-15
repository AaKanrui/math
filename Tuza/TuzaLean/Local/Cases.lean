import TuzaLean.Local.Lift

/-! # Affordability of the fifteen local shapes, in graph coordinates -/

noncomputable section
namespace Tuza.Local
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}


theorem shape_alone (a b c : V) (hn : [a,b,c].Nodup)
    (ht : ∀ T ∈ ({{a,b,c}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,c}}) 1 3 := by
  let P : Faces := [(0,1,2)]
  have he : evalP (chart [a,b,c] a) P = {{a,b,c}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_alone P [a,b,c] a rfl rfl checked_alone pay_alone hn (by rw [he]; exact ht)


theorem shape_two (a b c d : V) (hn : [a,b,c,d].Nodup)
    (ht : ∀ T ∈ ({{a,b,c},{a,b,d}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,c},{a,b,d}}) 1 2 := by
  let P : Faces := [(0,1,2),(0,1,3)]
  have he : evalP (chart [a,b,c,d] a) P = {{a,b,c},{a,b,d}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_two P [a,b,c,d] a rfl rfl checked_two pay_two hn (by rw [he]; exact ht)


theorem shape_distinct (a b c d x y : V) (hn : [a,b,c,d,x,y].Nodup)
    (ht : ∀ T ∈ ({{a,c,x},{a,b,c},{a,b,d},{b,d,y}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,c,x},{a,b,c},{a,b,d},{b,d,y}}) 2 4 := by
  let P : Faces := [(0,2,4),(0,1,2),(0,1,3),(1,3,5)]
  have he : evalP (chart [a,b,c,d,x,y] a) P = {{a,c,x},{a,b,c},{a,b,d},{b,d,y}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_distinct P [a,b,c,d,x,y] a rfl rfl checked_distinct pay_distinct hn (by rw [he]; exact ht)


theorem shape_equal (a b c d x : V) (hn : [a,b,c,d,x].Nodup)
    (ht : ∀ T ∈ ({{a,c,x},{a,b,c},{a,b,d},{b,d,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,c,x},{a,b,c},{a,b,d},{b,d,x}}) 2 4 := by
  let P : Faces := [(0,2,4),(0,1,2),(0,1,3),(1,3,4)]
  have he : evalP (chart [a,b,c,d,x] a) P = {{a,c,x},{a,b,c},{a,b,d},{b,d,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_equal P [a,b,c,d,x] a rfl rfl checked_equal pay_equal hn (by rw [he]; exact ht)


theorem shape_fan (a b c d x y : V) (hn : [a,b,c,d,x,y].Nodup)
    (ht : ∀ T ∈ ({{a,c,x},{a,b,c},{a,b,d},{a,d,y}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,c,x},{a,b,c},{a,b,d},{a,d,y}}) 2 4 := by
  let P : Faces := [(0,2,4),(0,1,2),(0,1,3),(0,3,5)]
  have he : evalP (chart [a,b,c,d,x,y] a) P = {{a,c,x},{a,b,c},{a,b,d},{a,d,y}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_fan P [a,b,c,d,x,y] a rfl rfl checked_fan pay_fan hn (by rw [he]; exact ht)


theorem shape_aawx (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{a,v,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{a,v,x}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(0,4,6)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{a,v,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_aawx P [a,b,c,u,v,w,x] a rfl rfl checked_aawx pay_aawx hn (by rw [he]; exact ht)


theorem shape_aaxy (a b c u v w x y : V) (hn : [a,b,c,u,v,w,x,y].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{a,v,y}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{a,v,y}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(0,4,7)]
  have he : evalP (chart [a,b,c,u,v,w,x,y] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{a,v,y}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_aaxy P [a,b,c,u,v,w,x,y] a rfl rfl checked_aaxy pay_aaxy hn (by rw [he]; exact ht)


theorem shape_acwu (a b c u v w : V) (hn : [a,b,c,u,v,w].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,u}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,u}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(2,4,3)]
  have he : evalP (chart [a,b,c,u,v,w] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,u}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_acwu P [a,b,c,u,v,w] a rfl rfl checked_acwu pay_acwu hn (by rw [he]; exact ht)


theorem shape_acwx (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,x}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(2,4,6)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,w},{c,v,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_acwx P [a,b,c,u,v,w,x] a rfl rfl checked_acwx pay_acwx hn (by rw [he]; exact ht)


theorem shape_acxu (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,u}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,u}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,3)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,u}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_acxu P [a,b,c,u,v,w,x] a rfl rfl checked_acxu pay_acxu hn (by rw [he]; exact ht)


theorem shape_acxx (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,x}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,6)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_acxx P [a,b,c,u,v,w,x] a rfl rfl checked_acxx pay_acxx hn (by rw [he]; exact ht)


theorem shape_acxy (a b c u v w x y : V) (hn : [a,b,c,u,v,w,x,y].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,y}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,y}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,7)]
  have he : evalP (chart [a,b,c,u,v,w,x,y] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{a,u,x},{c,v,y}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_acxy P [a,b,c,u,v,w,x,y] a rfl rfl checked_acxy pay_acxy hn (by rw [he]; exact ht)


theorem shape_bcvx (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,v},{c,v,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,v},{c,v,x}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,4),(2,4,6)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,v},{c,v,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_bcvx P [a,b,c,u,v,w,x] a rfl rfl checked_bcvx pay_bcvx hn (by rw [he]; exact ht)


theorem shape_bcxx (a b c u v w x : V) (hn : [a,b,c,u,v,w,x].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,x}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,x}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,6),(2,4,6)]
  have he : evalP (chart [a,b,c,u,v,w,x] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,x}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_bcxx P [a,b,c,u,v,w,x] a rfl rfl checked_bcxx pay_bcxx hn (by rw [he]; exact ht)


theorem shape_bcxy (a b c u v w x y : V) (hn : [a,b,c,u,v,w,x,y].Nodup)
    (ht : ∀ T ∈ ({{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,y}} : Finset (Finset V)), G.IsNClique 3 T) :
    Affordable G (edges G {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,y}}) 3 6 := by
  let P : Faces := [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,6),(2,4,7)]
  have he : evalP (chart [a,b,c,u,v,w,x,y] a) P = {{a,b,u},{a,c,v},{b,c,w},{a,b,c},{b,u,x},{c,v,y}} := by
    simp only [P,evalP,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    rfl
  rw [← he]
  exact lift_row row_bcxy P [a,b,c,u,v,w,x,y] a rfl rfl checked_bcxy pay_bcxy hn (by rw [he]; exact ht)

end Tuza.Local
