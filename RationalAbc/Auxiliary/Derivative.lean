import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Span
import RationalAbc.Auxiliary.Frames

/-!
# Divisibility lost under coefficient differentiation

Project 11, P.M68349. Suppose U₀^g divides the evaluated polynomial.
We vary the two inputs by independent Witt increments scaled by the
Teichmüller lift of U₀^(e+m). The key is to realize this variation by
a substitution on A, U, V that fixes U₀. Thus divisibility by U₀^g
survives the substitution.

Reading off the I-th coefficient of the increments then costs exactly
the scaling factor U₀^((e+m) · totalDegree p I). The result bounds the
loss even when the cost exceeds g, without any negative exponents.
-/

open MvPolynomial hiding totalDegree
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

-- Project 11 · P.M68349 · lines 8–52
section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

-- A zero head means one shift by Verschiebung. The characteristic-p product rule adds shifts.
private theorem pow_eq_iterate_verschiebung [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hwShift : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← hwShift, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

-- A term shifted by n places disappears modulo truncation at n.
private theorem truncate_shift_mul (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

-- Modulo truncation at m + 1, the (e + m)-th power of the head lift is a multiple of uᵉ.
private theorem teichmuller_pow_factor [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_eq_iterate_verschiebung hw (m + 1)
  -- In the binomial expansion, each term has either e factors of u or m + 1 factors of the difference.
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_shift_mul, add_zero, mul_comm c]

private theorem truncate_map_eq {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  truncate_eq_iff_lt.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, truncate_eq_iff_lt.1 h j hj]

end Witt

-- Project 11 · P.M68349 · lines 54–75
section Scaling
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

-- A level j variable gets a factor a^(pʲ). The resulting exponent is the total degree.
private theorem eval_scaled_monomial {ι : Type} {dep : ι → ℕ} (a : S) (J : WittMultiIndex dep) :
    evalWitt K dep (fun l => WittVector.teichmuller p (C a) * wittVariables p dep S l) (monomial J 1) =
      monomial J (a ^ totalDegree p J) := by
  have h : ∀ v : WittCoordIdx dep, (WittVector.teichmuller p (C a) * wittVariables p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [teichmuller_mul_coeff, Coord.coeff_index]
  rw [evalWitt, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, totalDegree, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem applyFrame_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    applyFrame B (fun i => t * z i) = fun i => t * applyFrame B z i :=
  Matrix.mulVec_smul _ t z

end Scaling

-- Project 11 · P.M68349 · lines 77–135
section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

-- The coefficient ring contains the three original slots. The outer variables encode two increments.
private abbrev BaseRing (K : Type) [Field K] (m : ℕ) : Type := WittCoordinatePolynomial K (constantDepth 3 (m + 1))

private abbrev IncrementRing (K : Type) [Field K] (m : ℕ) : Type :=
  WittCoordinatePolynomial (BaseRing K m) (constantDepth 2 (m + 1))

-- Pull a scaled increment back through the frame while fixing the head variable U₀.
private theorem exists_shift (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : BaseRing K m →ₐ[K] IncrementRing K m,
      φ (X (vanishingCoord m)) = C (X (vanishingCoord m)) ∧
      ∀ Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1)),
        φ (evalWitt K _ (applyFrame B' (powerPair p K m e)) Q) =
          evalWitt K _ (mapFamily (IsScalarTower.toAlgHom K (BaseRing K m) (IncrementRing K m) : _ →+* _)
                (applyFrame B' (powerPair p K m e)) +
            fun l => WittVector.teichmuller p (C (X (vanishingCoord m) ^ (e + m)) : IncrementRing K m) *
              wittVariables p (constantDepth 2 (m + 1)) (BaseRing K m) l) Q := by
  obtain ⟨c, hc⟩ := teichmuller_pow_factor (wittVariables p (constantDepth 3 (m + 1)) K 1) e m
  have hu : (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff 0 = X (vanishingCoord m) :=
    Coord.coeff_index (vanishingCoord m)
  rw [hu] at hc
  set incl : BaseRing K m →+* IncrementRing K m :=
    ↑(IsScalarTower.toAlgHom K (BaseRing K m) (IncrementRing K m)) with hincl
  set ε := wittVariables p (constantDepth 2 (m + 1)) (BaseRing K m)
  set t := WittVector.teichmuller p (C (X (vanishingCoord m) ^ (e + m)) : IncrementRing K m) with ht
  -- The factorization t = Uᵉ c holds through level m. No inverse of U is needed.
  have hFactor : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (wittVariables p _ K 1) ^ e * WittVector.map incl c) := by
    have h := truncate_map_eq incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  -- Shift A directly and V by a multiple of c. Keep U unchanged.
  set z : WittFamily p (Fin 3) (IncrementRing K m) :=
    ![WittVector.map incl (wittVariables p _ K 0) + t * applyFrame B ε 1,
      WittVector.map incl (wittVariables p _ K 1),
      WittVector.map incl (wittVariables p _ K 2) + WittVector.map incl c * applyFrame B ε 0] with hz
  have hTrunc : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (evalWitt K (constantDepth 3 (m + 1)) z : BaseRing K m →+* _) (wittVariables p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_eval_variables z
  refine ⟨evalWitt K _ z, ?_, fun Q => ?_⟩
  · rw [evalWitt_X]
    simp [vanishingCoord, hz, WittVector.map_coeff, hu, hincl]
  rw [map_evalWitt]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  simp only [mapFamily, Pi.add_apply, constantDepth]
  -- The equation B′ B = 1 cancels the frame on the new increment.
  have hshift : t * ε l = applyFrame B' (fun i => t * applyFrame B ε i) l := by
    rw [applyFrame_smul, applyFrame_mul, hB, applyFrame_one]
  rw [map_applyFrame, map_applyFrame, hshift, ← congrFun (applyFrame_add B' _ _) l]
  refine truncate_applyFrame B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, powerPair, Matrix.cons_val_zero, map_mul, map_pow, map_add, hTrunc,
      hFactor]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, powerPair, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hTrunc, hz]
    rfl

end Subst

-- Project 11 · P.M68349 · lines 137–148
theorem derivative_divisibility : DerivativeDivisibility := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hFixed, hφ⟩ := exists_shift (m := m) B B' hB e
  -- Apply the shift to the divisibility and expand at the original point.
  have hdvd := map_dvd φ hP
  rw [map_pow, hFixed, hφ P, evalWitt_add _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  -- A constant polynomial divides the entire expansion precisely when it divides every coefficient.
  have h := hdvd I
  simp only [← map_evalWitt, eval_scaled_monomial, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← sum_slotDegree, ← pow_mul, mul_comm] at h
  -- Outside the expansion support the derivative is zero.
  · rw [wittDerivative_eq_coeff, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end RationalAbcReading.Auxiliary
