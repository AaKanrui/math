import TuzaLean.Certificate
import TuzaLean.Graph

/-! The remaining bridge is isolated in `HasChargedCertificate`.
This file does not assert that every finite graph admits that certificate. -/

namespace Tuza

open scoped BigOperators

def HasChargedCertificate (k tau : ℕ) : Prop :=
  ∃ (N : ℕ) (weight : Fin N → ℝ) (state : Fin N → ChargedCertificate.State),
    (∀ i, 0 ≤ weight i) ∧
    (∑ i, weight i = 1) ∧
    (∀ i, ChargedCertificate.Pointwise (k : ℝ) (tau : ℝ) (state i)) ∧
    (0 ≤ ∑ i, weight i * ChargedCertificate.critical (k : ℝ) (tau : ℝ) (state i))

theorem nat_bound_of_charged_certificate {k tau : ℕ}
    (certificate : HasChargedCertificate k tau) : 235 * tau ≤ 624 * k := by
  obtain ⟨N, weight, state, hweight, hmass, hlocal, hcritical⟩ := certificate
  have h := ChargedCertificate.bound_of_certificate (k : ℝ) (tau : ℝ)
    (Finset.univ : Finset (Fin N)) weight state (fun i _ => hweight i) hmass
    (fun i _ => hlocal i) hcritical
  exact_mod_cast h

/-- The graph-to-certificate implication proved in TuzaLean.Final:
from a graph's optimal packings and covers, construct a charged certificate. -/
def CertificateRealization : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k tau : ℕ),
    PackingNumber G k → CoverNumber G tau → HasChargedCertificate k tau

theorem graph_bound_of_realization (realize : CertificateRealization)
    {V : Type} [Fintype V] {G : SimpleGraph V} {k tau : ℕ}
    (hk : PackingNumber G k) (ht : CoverNumber G tau) : 235 * tau ≤ 624 * k :=
  nat_bound_of_charged_certificate (realize V G k tau hk ht)

#print axioms nat_bound_of_charged_certificate
#print axioms graph_bound_of_realization

end Tuza
