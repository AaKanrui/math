import TuzaLean.Parameters
import TuzaLean.GroupedState
import TuzaLean.ResidualBounds
import TuzaLean.ColoringBound
import TuzaLean.PageCover

/-!
# A triangle cover of size at most 624/235 times the packing number

Take one optimal triple maximizing the face score. All the estimates
use this same triple and the same greedy grouping of its free pages.
The private-hinge count is the number of *distinct* edges in the image
of the private marks, not the number of marks.
-/

namespace Tuza
open FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {k tau : ℕ}

/-- Realize the numerical certificate directly from the two graph extrema. -/
theorem graph_certificate [Finite V]
    (hk : PackingNumber G k) (ht : CoverNumber G tau) :
    HasChargedCertificate k tau := by
  letI := Fintype.ofFinite V
  obtain ⟨O,A,P,h,rfl⟩ := score_optimal_exists hk
  obtain ⟨gs,hg⟩ := optimal_greedyGrouping (G:=G) (O:=O) (A:=A) (P:=P)
  exact grouped_certificate h ht hg
    (estimates_of_grouped_bounds h.toOptimal ht hg (h.toOptimal.double_bounds ht)
      (h.toOptimal.residual_bounds ht hg) (h.toOptimal.page_cover ht hg)
      (coloring_bound h.toOptimal ht hg))

/-- `CertificateRealization` is a consequence, not an assumption. -/
theorem certificate_realization : CertificateRealization :=
  fun _ _ _ _ _ hk ht => graph_certificate hk ht

/-- The bound for arbitrary choices of the two optimal cardinalities. -/
theorem cover_packing_bound [Finite V] (hk : PackingNumber G k) (ht : CoverNumber G tau) :
    235 * tau ≤ 624 * k :=
  nat_bound_of_charged_certificate (graph_certificate hk ht)

/-- Every finite simple graph satisfies `235 τ ≤ 624 ν`. -/
theorem triangle_cover_bound [Finite V] (G : SimpleGraph V) :
    235 * triangleCoverNumber G ≤ 624 * trianglePackingNumber G :=
  cover_packing_bound (trianglePackingNumber_spec G) (triangleCoverNumber_spec G)

#print axioms graph_certificate
#print axioms certificate_realization
#print axioms cover_packing_bound
#print axioms triangle_cover_bound
end Tuza
