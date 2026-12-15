/- Reading edition
Uses unbounded search for a primitive recursive checker with guaranteed witnesses to
compute least certificates and their inclusive partial sums.
-/

module

public import P.Vojta.E.EncodedPolynomialAndAtlasCertificates

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

private lemma computable_least_certificate (hc : CertificateCheckPrimrec) (h : CertificateSearchTotal) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma computable_sum_least_certificates (hc : CertificateCheckPrimrec) (h : CertificateSearchTotal) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have hComputable : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computable_least_certificate hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) hComputable).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem computable_certificate_bound : CertificateBoundComputability := fun hc h =>
  (computable_sum_least_certificates hc h).comp Computable.succ |>.of_eq fun _ => rfl

end ArithmeticCore.V.SchemeSetting2
