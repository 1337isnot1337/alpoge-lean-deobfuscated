import RationalAbc.LocalEstimate.ResolutionChanges
import Mathlib.RingTheory.Binomial

/-!
# Extracting a one-parameter shear from a third flag

Suppose a third flag P complements the lower cuts. Changing to the
resolution for P gives a triangular operator u. The binomial shift
assumption controls how far this operator can mix the weights.
Insert a pair of diagonal binomial operators around u and sum over
pairs of total degree n. On the block (a,b) the scalar is exactly
binom(b−a,n), by Vandermonde's identity.

After pulling back by the inverse change of resolution, only row
b−n can survive in column b. This forces the product formula for
the blocks of u, and the binomial theorem then gives additivity of
the shear obtained by rescaling block (a,b) by α^(b−a).

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M33961 · line 40
def chooseWeight (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)

-- Project 11 · P.M16939 · lines 15–33
structure TriangularChange (G : IntegerResolution M) (P : ℤ → M.Sub Unit) (u w : M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  anti : Antitone P
  shift : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.atLeast i).mapEnd u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  triangular : ∀ a b, b < a → G.π a * u * G.π b = 0
  inv_triangular : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def binomialOperator (G : IntegerResolution M) (u : M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) : M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.diagonal (chooseWeight K (-1) 0 p.1) * u * G.diagonal (chooseWeight K 1 0 p.2)

variable {G : IntegerResolution M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleModel.endomorphismAlgebra}

theorem binomial_block (n : ℕ) (a b : ℤ) :
    G.π a * binomialOperator G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [binomialOperator, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [IntegerResolution.diagonal_block, chooseWeight, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

-- Project 11 · P.M16939 · lines 35–78
namespace TriangularChange
variable (h : TriangularChange G P u w)
include h

theorem vanishes (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * binomialOperator G u n * G.π b = 0 := by
  rw [binomial_block]
  rcases lt_or_ge b a with hb | hb
  · rw [h.triangular a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem maps_cut (n : ℕ) (j : ℤ) : (G.atLeast j).mapEnd (w * binomialOperator G u n) ≤ G.atLeast (j - n) := by
  have le : (G.atLeast j).mapEnd (binomialOperator G u n) ≤ P (j - n) := Sub.mapEnd_sum_le fun p hp => by
    rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
    refine (Sub.mapEnd_mono _ ((Sub.mapEnd_mono _ (IntegerResolution.diagonal_stabilizes_atLeast G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.shift p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [Sub.mapEnd_mul]
  refine (Sub.mapEnd_mono w le).trans ?_
  rw [← h.flag, ← Sub.mapEnd_mul, h.inv_mul, Sub.mapEnd_one]

theorem off_degree (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * binomialOperator G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine G.proj_mul_eq_zero_of_image_le_atLeast ?_ hab
    rw [operatorImage_mul]
    exact (Sub.mapEnd_mono _ (G.image_le_atLeast le_rfl)).trans (h.maps_cut n b)
  · rw [mul_assoc, ← mul_assoc]
    refine IntegerResolution.mul_eq_zero G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.inv_triangular a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.vanishes n (hab.trans_le hd), mul_zero]

theorem composition_block (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have factor : ∀ c, G.π c * binomialOperator G u n * G.π b = G.π c * u * G.π (b - n) * (w * binomialOperator G u n * G.π b) := fun c => by
    rw [← IntegerResolution.mul_eq_single G (b - n) fun d hd => by rw [mul_assoc, h.off_degree n hd, mul_zero]]
    calc G.π c * binomialOperator G u n * G.π b = G.π c * (u * w) * binomialOperator G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := factor (b - n)
  rw [h.diag, binomial_block, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← binomial_block, factor, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

-- Project 11 · P.M16939 · lines 80–124
theorem exists_rescaled (α : K) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.orthogonal a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.orthogonal a b hab.ne', h.triangular a b hab, smul_zero]
  · refine ⟨G.diagonal (fun i => α ^ (-i)) * u * G.diagonal fun i => α ^ i, fun a b => ?_⟩
    rw [IntegerResolution.diagonal_block]
    rcases lt_or_ge b a with hb | hb
    · rw [h.triangular a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem rescaled_add {f : K → M.toSubmoduleModel.endomorphismAlgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine IntegerResolution.ext_blocks G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.triangular a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.triangular c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.triangular a b hb, smul_zero, IntegerResolution.mul_eq_zero G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [IntegerResolution.mul_eq_sum G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.composition_block n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end TriangularChange

-- Project 11 · P.M16939 · lines 126–157
structure AdaptedShear (G : IntegerResolution M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (u : K → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  zero : U 0 = 1
  degree : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  block : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  triangular : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.atLeast i).mapEnd (u 1) = P i
  stable : ∀ T, (∀ i, Stabilizes (G.π i) T) → (∀ i, T = T ⊓ P i ⊔ T ⊓ G.below i) → ∀ l, Stabilizes (U l) T

theorem exists_adapted_shear (G : IntegerResolution M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.below i))
    (k : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, AdaptedShear G P U u := by
  obtain ⟨G', ge, lt⟩ := IntegerResolution.exists_of_same_below G anti c
  obtain ⟨u, hu⟩ := G.assemble G'.π
  obtain ⟨w, hw⟩ := G'.assemble G.π
  have h : TriangularChange G P u w := ⟨anti, k, fun i => (IntegerResolution.map_atLeast_change lt hu i).trans (ge i),
    IntegerResolution.change_left_inv (fun i => (lt i).symm) hw hu, IntegerResolution.change_left_inv lt hu hw, fun _ _ => IntegerResolution.change_triangular lt hu,
    fun _ _ => IntegerResolution.reverse_change_triangular lt hw, IntegerResolution.change_diagonal lt hu⟩
  choose f hf using h.exists_rescaled
  choose U hU using fun l : ℕ => G.assemble fun j => G.π (j - l) * u
  refine ⟨U, f, G.ext_columns fun j => ?_, fun i l => G.ext_columns fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.rescaled_add hf, fun i => ?_, fun T hT hP l => G.stable_of_blocks fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.orthogonal _ _ hj, G.orthogonal i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.triangular i j hij, smul_zero]
  · rw [← h.flag, IntegerResolution.ext_blocks G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stabilizes_iff_split T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
