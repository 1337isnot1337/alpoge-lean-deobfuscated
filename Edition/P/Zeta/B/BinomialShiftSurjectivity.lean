/- Reading edition
Shows the binomial matrix at zero is the identity, binomial coefficients below p are units
mod pᵏ, and the coordinate shift map is surjective, transferring approximation to the cone
evaluation.
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BinomialExtractionAndProfileShifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.BinomialShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2
open AuxiliaryTheory.PrimeCoordinates.Locality

theorem binomialMatrix_zero {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomialMatrix (0 : R) Z = Z := by
  funext i
  simp only [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem choose_isUnit_mod_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (hJLtP : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def coordShiftHom (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => IsSaturated2.sub2 r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [IsSaturated2.sub2, Pi.add_apply]
    split_ifs <;> ring)

theorem coordShiftHom_surjective {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (hMKLe : m + k = r) (hrp : r < p) :
    Function.Surjective (coordShiftHom r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [coordShiftHom, AddMonoidHom.mk'_apply, IsSaturated2.sub2]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (choose_isUnit_mod_prime_pow (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem approx_transfer_conePrimeEval {w : ZeroEstimates.Setup2} {n r m k : ℕ} (hMKLe : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (hrLtP : r < (P : ℕ)) {a : ProfileFamily m} (ha : IsDecreasingTable n a)
    {y : (SampleDomain → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : ApproxLe δ (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n a) y) :
    ApproxLe δ (conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k a) P) fun E => y fun o i => IsSaturated2.sub2 r k m (fun l => E o ((), l)) i := by
  unfold ApproxLe at h ⊢
  intro E E' hEEPair
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := nondegenerate_pair_iff.1 hEEPair
  let rowJet : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have hRowJetSurj : Function.Surjective rowJet := fun x => ⟨(x, 0), by simp [rowJet]⟩
  have hsum : Uniform2 (fun ω => E ω + E' ω) := Uniform2.comp hEEPair (uniform_fibers_surjective_add_hom rowJet hRowJetSurj)
  let unitIndexEquiv : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), Uniform2 F →
      conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k a) P F =
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) n a (fun o => IsSaturated2.sub2 r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : Uniform2 (fun o (i : Fin (r + 1)) => F o ((), i)) := nondegenerate_comp_equiv hF unitIndexEquiv
    have ht := IsSaturated2.eval_shift_eq_eval_extraction (w.sys P h7) hrLtP hMKLe ha hF' 0
    simp only [finiteShellPoint, Int.cast_zero, binomialMatrix_zero] at ht
    rw [conePrimeEval, dif_pos h7]
    exact ht
  have e1 : conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k a) P (fun ω => E ω + E' ω) =
      ZeroEstimates.Cone.coneSum2 (w.sys P h7) n a (fun o => IsSaturated2.sub2 r k m (fun l => E o ((), l)) +
        IsSaturated2.sub2 r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (coordShiftHom r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have hJetPairNondeg : Uniform2 (pair2 (fun o => IsSaturated2.sub2 r k m (fun l => E o ((), l)))
      (fun o => IsSaturated2.sub2 r k m (fun l => E' o ((), l)))) := by
    have hs := coordShiftHom_surjective hP n hMKLe hrLtP
    have := Uniform2.comp hEEPair (uniform_fibers_surjective_add_hom ((coordShiftHom r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (coordShiftHom r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ hJetPairNondeg

end ZetaTheory.Full2.BinomialShift
