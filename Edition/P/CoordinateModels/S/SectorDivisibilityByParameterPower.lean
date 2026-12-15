/- Reading edition
Proves that evaluating auxiliary polynomials and their derivatives at matrix-twisted Witt
points over a polynomial ring is divisible by an explicit power of the variable.
-/

module
public import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives
public import Q.SpecialSubvarieties.T.TorusReflectionWeightAndPoleOrder

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem ev_rename_fst {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin d) S)
    (Q : CoordPolynomial K (fun _ : Fin d => m + 1)) :
    WittAuxiliary.ev K z (rename (fun v : CoordIndex (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem exists_rename_eq_of_supported {d : ℕ} {P : MvPolynomial (WittAuxiliary.V d) K}
    (hP : P ∈ supported K {v : WittAuxiliary.V d | v.2 ≤ m}) :
    ∃ Q : CoordPolynomial K (fun _ : Fin d => m + 1),
      rename (fun v : CoordIndex (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hVMem => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP hVMem)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem X_pow_dvd_ev_perturbed {P : MvPolynomial (WittAuxiliary.V 2) K} (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      WittAuxiliary.ev K (WittAuxiliary.act2 (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, hPhiSpec⟩ := WittAuxiliary.exists_local_filtration_at (0 : k)
  simp only [map_zero, sub_zero] at hΦ hPhiSpec
  refine hPhiSpec _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (WittAuxiliary.ev K _ P) ∈ _
  rw [WittAuxiliary.ev_map_eq]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have hWZero (a) : WittAuxiliary.HasWittDegreeBound Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have hCoeffMem (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have hActionEq : (fun i => W ((WittAuxiliary.act2 (B' b) ![u ^ e * u', l] + ε) i)) = WittAuxiliary.act2 (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + WittAuxiliary.act2 B (fun i => W (ε i)) i) := by
    rw [WittAuxiliary.arithmeticAction_add_apply, WittAuxiliary.arithmeticAction_comp_apply, hB, WittAuxiliary.arithmeticAction_one_apply]
    funext i
    rw [Pi.add_apply, map_add, hW, WittAuxiliary.map_arithmeticAction]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := WittAuxiliary.Saturation.change_support_weight_bound (Z := W u) (S := ![W u', W l]) (η := WittAuxiliary.act2 B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (hWZero u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact hWZero _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => WittAuxiliary.HasWittDegreeBound.act2 hk B (fun i j _ => hCoeffMem i j) i) (by rwa [hsum])
  rw [hsum, ← hActionEq] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) I

theorem X_pow_dvd_ev_deriv [Infinite k] {Q : CoordPolynomial K (fun _ : Fin 2 => m + 1)}
    (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T (rename (fun v : CoordIndex (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : WittMultiIndex (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittAuxiliary.act2 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : CoordIndex (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (WittAuxiliary.act2 (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (WittAuxiliary.act2 (B' b) ![u ^ e * u', l])).toRingHom (wittAdditionPullback p _ K Q)).coeff I := by
    rw [coeff_map, diff_eq_coeff_addition_pullback]
    rfl
  rw [← hwt, hG]
  refine WittAuxiliary.coeff_dvd_of_weighted_eval_dvd w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : CoordinateFamily p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hXPowDvd (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have hEvMonomial (J : WittMultiIndex (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := X_pow_dvd_ev_perturbed hP b hB he hu hu' hl hXPowDvd
  rw [ev_rename_fst, ev_add_taylor _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [hEvMonomial]
  all_goals rfl

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
