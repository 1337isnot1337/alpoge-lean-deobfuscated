/- Reading edition
Defines algebraic integers whose conjugates are bounded by e^B with controlled degree,
proves closure under sums, products, powers, roots and determinants, and derives a
Siegel-type bound for kernel spanning vectors.
-/

import P.PureShimura.B.BoundedDegreeNumberFieldData
import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.B.BoundedDegreeIntegralClosureGenerators
import P.PureShimura.C.CramerKernelSpanAndIntegralBounds
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FurtherProperties
open Matrix
structure IsBoundedAlgebraic (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ InBoundedDegreeField (Real.exp B - 1) d
def HasBoundedRepresentative {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, IsBoundedAlgebraic B (s * x i)
def siegelKernelSpanBound : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, IsBoundedAlgebraic B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, IsBoundedAlgebraic (ρ * (B + ρ)) (v j)}
theorem ext : ResiduePowerLifting := of_countable_embedding_extension fun L c => (Siegel2.F.complex_extensions_and_independence L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem IsBoundedAlgebraic.to_combined_input (h : IsBoundedAlgebraic B x) : W.IsBoundedAlgebraic B x := ⟨h.1, h.2⟩
theorem le_exp_sub_one (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem exp_sub_one_add_le (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (le_exp_sub_one B)) (b'.trans (le_exp_sub_one B'))]
theorem truncatedExp (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (le_exp_sub_one B)), le_exp_sub_one B']
theorem IsBoundedAlgebraic.nonneg_of_ne_zero (h : IsBoundedAlgebraic B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.degreeBound_nonneg)
theorem IsBoundedAlgebraic.degree4 (h : IsBoundedAlgebraic B x) (b : 0 ≤ B) : InBoundedDegreeField (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, coordinate_data_bot.mono (b.trans (le_exp_sub_one B)), e ▸ zero_mem _⟩) id
theorem IsBoundedAlgebraic.of_dist_le2 {K} {t : ℝ} (h : W.IsBoundedAlgebraic B x) (k : HasBoundedDegree t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : IsBoundedAlgebraic B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem exists_common_field_of_bounded {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, IsBoundedAlgebraic B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, HasBoundedDegree (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (exists_common_field_of_finset s fun i m => (h i m).degree4 b).imp fun _ a => ⟨a.1.mono (truncatedExp b b' l), a.2⟩
namespace P
theorem mono (h : IsBoundedAlgebraic B x) (hB : B ≤ B') : IsBoundedAlgebraic B' x :=
  ⟨h.1, (W.CramerKernelSpan.mono h.to_combined_input hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem topPath : IsBoundedAlgebraic B 0 := ⟨isIntegral_zero, W.CramerKernelSpan.topPath.2, .inl rfl⟩
theorem one2 : IsBoundedAlgebraic 0 1 := .of_dist_le2 W.CramerKernelSpan.one2 coordinate_data_bot (one_mem _) (le_exp_sub_one 0)
theorem mul (h : IsBoundedAlgebraic B x) (h' : IsBoundedAlgebraic B' y) : IsBoundedAlgebraic (B + B') (x * y) := ⟨h.1.mul h'.1, (W.CramerKernelSpan.mul h.to_combined_input h'.to_combined_input).2, or_iff_not_imp_left.2 fun z =>
  have a := h.nonneg_of_ne_zero (left_ne_zero_of_mul z)
  have b := h'.nonneg_of_ne_zero (right_ne_zero_of_mul z)
  ((h.degree4 a).of_mem_compositum (h'.degree4 b) fun _ => mul_mem).mono (exp_sub_one_add_le a b)⟩
theorem pow (h : IsBoundedAlgebraic B x) (n : ℕ) : IsBoundedAlgebraic (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using one2
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : IsBoundedAlgebraic B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using topPath
  exact .of_dist_le2 ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ coordinate_data_bot (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem signOf (h : IsBoundedAlgebraic B x) (q : ℕ) : IsBoundedAlgebraic B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem abelianProd {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, IsBoundedAlgebraic (b i) (f i)) :
    IsBoundedAlgebraic (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem ratio_scalar_descends {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, IsBoundedAlgebraic B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : IsBoundedAlgebraic (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact topPath
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, k1_2, k2⟩ := exists_common_field_of_bounded _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).nonneg_of_ne_zero (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .of_dist_le2 (W.CramerKernelSpan.ratio_scalar_descends s c f (fun i m => (h i m).to_combined_input) hc) k1_2 (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (k2 j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, IsBoundedAlgebraic B (M i j)) : IsBoundedAlgebraic (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (ratio_scalar_descends (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => abelianProd Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem hSizeBound18 : siegelKernelSpanBound := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.CramerKernelSpan.exists_minor_basis a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact topPath
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (signOf (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : IsBoundedAlgebraic B x) : IsBoundedAlgebraic B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem of_pow2 (hn : 0 < n) (hB : 0 ≤ B) (h : IsBoundedAlgebraic B (x ^ n)) : IsBoundedAlgebraic (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.degree4 hB).of_pow2 hn (y := Real.exp n - 1) (by linarith [le_exp_sub_one n, le_exp_sub_one (Real.exp n - 1)])).mono (exp_sub_one_add_le hB n.cast_nonneg))⟩
theorem isBoundedAlgebraic_of_root_of_unity (hn : 0 < n) (h : x ^ n = 1) : IsBoundedAlgebraic n x := by simpa using of_pow2 hn le_rfl (h ▸ one2)
theorem indexWeight {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.IsBoundedAlgebraic B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    IsBoundedAlgebraic B x := .of_dist_le2 h ⟨i, l⟩ m (le_exp_sub_one B)
theorem relfinrank_bounds_of_orbit_card {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.IsBoundedAlgebraic (t + B + B') x) (a : ∀ i, IsBoundedAlgebraic B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    IsBoundedAlgebraic (t + B + B') x := by
  obtain ⟨K, k1_2, k2⟩ := exists_common_field_of_bounded Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, hLSpec⟩ := k1_2.relfinrank_bounds_of_orbit_card ext h.1.tower_top T c fun σ e => o σ fun i => e _ (k2 i (Finset.mem_univ i))
  exact .of_dist_le2 h l1 hLSpec (le_trans (add_le_add le_rfl (le_exp_sub_one _)) (exp_sub_one_add_le (add_nonneg t0 b) b'))
theorem flagWeights_of_le (h : IsBoundedAlgebraic B x) (l : B ≤ n) : PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, hPSpec⟩ := ((mono h l).degree4 n.cast_nonneg).doubleCoverPoly ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := PureShimuraBounds2.K.IsPlaneNorm.two_pow_le_ack 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ PureShimuraBounds2.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (PureShimuraBounds2.K.IsPlaneNorm.quadratic_le_ack_ack 0 ((ack 3)^[4] n))))).trans ((PureShimuraBounds2.K.IsPlaneNorm.iterate_le_dominating_scale 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), hPSpec⟩
end P

end PureShimura2.FurtherProperties
