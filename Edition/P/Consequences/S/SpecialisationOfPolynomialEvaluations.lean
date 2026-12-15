/- Reading edition
Establishes arithmetic rules for specialisation on its domain and proves compatibility
with polynomial evaluation through the induced coefficient homomorphism.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalDerivativeReduction
open ArithmeticCore.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem2 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem2 z (one_mem _)]
  exact map_one z.φ

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem2 z (zero_mem _)]
  exact map_zero z.φ

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_phi_of_mem2 z hx, val_eq_phi_of_mem2 z hy, val_eq_phi_of_mem2 z (add_mem hx hy), ← map_add]
  rfl

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem2 z hx, val_eq_phi_of_mem2 z hy, val_eq_phi_of_mem2 z (mul_mem hx hy), ← map_mul]
  rfl

theorem sum_mem_and_val_sum2 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using val_zero2 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [mem_and_val_add z h1 h2, h3]⟩

theorem prod_mem_and_val_prod {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using val_one2 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [mem_and_val_mul z h1 h2, h3]⟩

theorem val_ne_zero_of_inv_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← val_one2 z, ← mul_inv_cancel₀ h0, mem_and_val_mul z hx hx', h, zero_mul] : (1 : F) = 0)

theorem val_div_of_val_ne_zero {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have hValNeZero : y ≠ 0 := fun h => hy0 (by rw [h, val_zero2])
  rw [eq_div_iff hy0, ← mem_and_val_mul z hxy hy, div_mul_cancel₀ _ hValNeZero]

variable {k : Type} [Field k] [Algebra k K]

def coefficientHom2 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem coefficient_hom_apply (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    coefficientHom2 z hk c = z.val (algebraMap k K c) := (val_eq_phi_of_mem2 z (hk c)).symm

theorem aeval_mem_and_val_aeval8 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (coefficientHom2 z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [coefficient_hom_apply] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [mem_and_val_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [mem_and_val_mul z hp.1 (hw l), hp.2]⟩

end ArithmeticResults.LogCotangent2.LocalDerivativeReduction
