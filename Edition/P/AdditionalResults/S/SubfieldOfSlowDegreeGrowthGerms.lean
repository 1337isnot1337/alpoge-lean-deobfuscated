/- Reading edition
Defines the subfield of germs of rational functions whose degrees are eventually dominated
by a given growth function, and shows it is closed under roots of monic polynomials with
coefficients inside.
-/

import P.AdditionalResults.D.DegreeAndHeightOnRationalFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open ArithmeticBackground (indexWeight IndexSet)
def boundedHeightSubfield (m : ℕ → ℕ) : Subfield (Germ hyperfilterNat Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in hyperfilterNat, c * indexWeight Qbar (germRep u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), eventually_out_mul a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (indexWeight_mul_le (germRep a n) (germRep b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), eventually_out_add a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (multiIndexWeight_add (germRep a n) (germRep b n))]
  one_mem' c := (eventually_out_one (K := Φ)).mono fun n z => by rw [z, degree_one_eq_zero]; exact Nat.zero_le _
  zero_mem' c := eventually_rep_zero.mono fun n z => by rw [z, ← map_zero (algebraMap Qbar Φ), degree_algebraMap_eq_zero]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, eventually_out_neg a] with n x z
    have := indexWeight_mul_le (algebraMap Qbar Φ (-1)) (germRep a n)
    rw [degree_algebraMap_eq_zero, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, eventually_out_inv a] with n x z using by rwa [z, degree_inv_eq]
theorem mem_slowDegreeSubfield_iff {m : ℕ → ℕ} {u : ℕ → Φ} : germRingHom4 Φ u ∈ boundedHeightSubfield m ↔ ∀ c, ∀ᶠ n in hyperfilterNat, c * indexWeight Qbar (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in hyperfilterNat, c * indexWeight Qbar (germRep (u : Germ hyperfilterNat Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((eventually_out_coe u).mono fun _ h => by rw [h])
theorem mem_slowDegreeSubfield_of_monic_root {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ hyperfilterNat Φ} (h : ∀ i, w i ∈ boundedHeightSubfield m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ boundedHeightSubfield m := fun c => by
  have : germRingHom4 Φ (∑ i, germRep (w i) * germRep u ^ (i : ℕ)) = germRingHom4 Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, germRingHom4 Φ (germRep a) = a from out_coe_eq, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), eventually_out_one (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : germRep (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (ArithmeticBackground.degree_root_le_height_coeffs (k := Qbar) (fun i => germRep (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (ArithmeticBackground.height_le_sum_degree_ratios _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end SupplementaryConditions.TraceForms.U
