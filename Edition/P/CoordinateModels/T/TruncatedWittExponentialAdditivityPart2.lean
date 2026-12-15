/- Reading edition
Defines truncated Witt exponentials and, combining logarithmic derivative congruences with
ghost component expansions, proves they convert Witt vector addition into multiplication
on elements with vanishing pᵑ-th power.
-/

module
public import P.CoordinateModels.A.ArtinHasseCoefficientIntegralityPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def truncWittExp {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem map_truncWittExp {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (truncWittExp b n ξ ν) = truncWittExp (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [truncWittExp, map_prod, map_sum]
variable {T : Type*} [CommRing T]

theorem truncWittExp_poly_eq_prod_comp (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    truncWittExp (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (cut2 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [truncWittExp, cut2]
theorem scaled_ghostLogSeries_comp_dvd (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (ghostLogSeries p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (ghostLogSeries p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [ghostLogSeries, sum_comp, Finset.mul_sum, mul_comp, C_comp, pow_comp, X_comp, map_one,
      one_mul, pow_add, pow_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => (pow_dvd_pow X ?_).mul_left _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
theorem ghostLogSeries_ghost_eq (n : ℕ) (ξ : WittVector p T) :
    ghostLogSeries p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  simp only [ghostLogSeries, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n) fun _ _ => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp
theorem truncWittExp_isLogDerivMod {b : ℕ → T} {n : ℕ}
    (hb : IsLogDerivMod (p ^ n) (cut2 b (p ^ n)) (ghostLogSeries p (fun _ => 1) n))
    (ξ : WittVector p T) : IsLogDerivMod (p ^ n) (truncWittExp (fun i => C (b i)) n (WittVector.map C ξ) X)
      (ghostLogSeries p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [truncWittExp_poly_eq_prod_comp]
  refine (IsLogDerivMod.abelianProd _ fun k _ => hb.comp _ (pow_ne_zero k hp.out.ne_zero)).congr ?_
  rw [ghostLogSeries_ghost_eq, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => scaled_ghostLogSeries_comp_dvd n k _
theorem truncWittExp_coeff_zero {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (truncWittExp (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, truncWittExp, eval_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp [hb]
  · intro i _ hi
    simp [zero_pow hi, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · exact fun h => absurd (Finset.mem_range.2 (pow_pos hp.out.pos n)) h
theorem truncWittExp_add_dvd [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (hNonneg6 : b 0 = 1)
    (hb : IsLogDerivMod (p ^ n) (cut2 b (p ^ n)) (ghostLogSeries p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ truncWittExp (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      truncWittExp (fun i => C (b i)) n (WittVector.map C ξ) X *
        truncWittExp (fun i => C (b i)) n (WittVector.map C η) X := by
  refine (truncWittExp_isLogDerivMod hb (ξ + η)).X_pow_dvd_sub (((truncWittExp_isLogDerivMod hb ξ).mul
    (truncWittExp_isLogDerivMod hb η)).congr ?_) ?_ (ghostLogSeries_coeff_zero hp.out.ne_zero _ _)
  · simp only [ghostLogSeries, map_add, add_mul, Finset.sum_add_distrib, sub_self, dvd_zero]
  · rw [mul_coeff_zero, truncWittExp_coeff_zero hNonneg6, truncWittExp_coeff_zero hNonneg6, truncWittExp_coeff_zero hNonneg6,
      mul_one]
theorem truncWittExp_add_of_nilpotent {b : ℕ → ℤ_[p]} {n : ℕ} (hNonneg6 : b 0 = 1)
    (hb : IsLogDerivMod (p ^ n) (cut2 b (p ^ n)) (ghostLogSeries p (fun _ => 1) n)) {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    truncWittExp (fun i => f (b i)) n (ξ + η) ν =
      truncWittExp (fun i => f (b i)) n ξ ν * truncWittExp (fun i => f (b i)) n η ν := by
  let φ : MvPolynomial (Bool × ℕ) ℤ_[p] →+* S :=
    MvPolynomial.eval₂Hom f fun i => if i.1 then η.coeff i.2 else ξ.coeff i.2
  let W (c : Bool) : WittVector p (MvPolynomial (Bool × ℕ) ℤ_[p]) :=
    WittVector.mk p fun k => MvPolynomial.X (c, k)
  have hW : WittVector.map φ (W false) = ξ ∧ WittVector.map φ (W true) = η :=
    ⟨WittVector.ext fun k => by simp [φ, W], WittVector.ext fun k => by simp [φ, W]⟩
  have key (V : WittVector p _) : eval₂RingHom φ ν (truncWittExp (fun i => C (MvPolynomial.C (b i))) n
      (WittVector.map C V) X) = truncWittExp (fun i => f (b i)) n (WittVector.map φ V) ν := by
    rw [map_truncWittExp]
    rw [show WittVector.map (eval₂RingHom φ ν) (WittVector.map C V) = WittVector.map φ V from
      WittVector.ext fun k => by simp]
    simp [φ]
  have hb' := hb.map (MvPolynomial.C (σ := Bool × ℕ))
  rw [map_truncSeries, map_ghostLogSeries] at hb'
  simp only [map_one] at hb'
  obtain ⟨D, hD⟩ := truncWittExp_add_dvd (by simp [hNonneg6]) hb' (W false) (W true)
  have h := congrArg (eval₂RingHom φ ν) hD
  rw [map_sub, map_mul, key, key, key, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, hν,
    zero_mul, map_add, hW.1, hW.2, sub_eq_zero] at h
  exact h
end AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
