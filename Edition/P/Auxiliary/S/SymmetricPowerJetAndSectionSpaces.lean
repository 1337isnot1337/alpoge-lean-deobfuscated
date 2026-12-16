/- Reading edition
For invertible matrices, proportional first rows give equal branch spaces. With c ≠ 0 and e ≥
2R, derive the branch for (c,−a) via a truncated symmetric power and integer steps of radius R.
-/

module

public import P.Auxiliary.S.SupportFiltrationScores
public import P.Auxiliary.S.SubmoduleExpressionNormalForms
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open LocalModels SubmoduleModel.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem pow_entry_dvd_symPowMatrix (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symPowMatrix g e i j := by
  rw [symPowMatrix, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [linearForm, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem symPowMatrix_eq_zero_of_upper_zero (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symPowMatrix g e i j = 0 := by
  have := pow_entry_dvd_symPowMatrix (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem symPowMatrix_triangular_apply (a c : A) (j i : Fin e) :
    symPowMatrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : linearForm !![1, a; 0, c] 0 = X + C a := by simp [linearForm]
  have l' : linearForm !![1, a; 0, c] 1 = C c := by simp [linearForm]
  rw [symPowMatrix, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def truncatedSymPowMatrix (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symPowMatrix !![1, a; 0, c] e

theorem trunc_mul_apply {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem truncSymPow_apply {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    truncatedSymPowMatrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [truncatedSymPowMatrix, trunc_mul_apply h, symPowMatrix_triangular_apply]
  rfl

theorem cast_truncSymPow {q : ℕ} (h : q ≤ e) (a c : ℕ) : intMatrixCast ℚ (truncatedSymPowMatrix (a : ℤ) c q e) = truncatedSymPowMatrix (a : ℚ) c q e := by
  ext j i
  simp [truncSymPow_apply h]

theorem pow_dvd_truncSymPow_mul_symPow {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncatedSymPowMatrix a c q e * symPowMatrix g e) j i := by
  rw [truncatedSymPowMatrix, Matrix.mul_assoc, ← symPowMatrix_mul, trunc_mul_apply h]
  simpa [Matrix.mul_apply] using pow_entry_dvd_symPowMatrix (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_const_product_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (productSub U).map t ≤ productSub V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_productSub_iff _ _).2 fun k => ?_
  have : (fun _ : Unit => matrixAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrixAction_apply]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((mem_productSub_iff _ _).1 hx i))

def coefficientStepSpace (z : M.F) (R e : ℕ) : M.Sub (Fin e) := productSub fun j : Fin e => z.step (R - j)
def branchSpace (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (coefficientStepSpace z R e).map (symPowMatrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem branchSpace_one : branchSpace 1 z R e = coefficientStepSpace z R e := by rw [branchSpace, symPowMatrix_one, SubmoduleModel.Sub.map_one2]

theorem branchSpace_le_of_first_row_proportional (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : branchSpace g' z R e ≤ branchSpace g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [branchSpace, e₁, symPowMatrix_mul, ← SubmoduleModel.Sub.map_map2]
  refine map_mono2 _ (map_const_product_le fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (symPowMatrix_eq_zero_of_upper_zero e₂ hlt)

theorem branchSpace_eq_of_first_row_proportional (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    branchSpace g' z R e = branchSpace g z R e :=
  le_antisymm (branchSpace_le_of_first_row_proportional hg h) (branchSpace_le_of_first_row_proportional hg' (by linear_combination -h))

theorem comap_branchSpace_mul (hγ : γ.det ≠ 0) : (branchSpace (g * γ) z R e).comap2 (symPowMatrix γ e) = branchSpace g z R e := by
  rw [branchSpace, symPowMatrix_mul, ← SubmoduleModel.Sub.map_map2, comap_map_eq2,
    comap_bot_of_leftInverse (Matrix.nonsing_inv_mul _ (det_symPowMatrix_ne_zero hγ e).isUnit), sup_bot_eq, branchSpace]

theorem stepSpace_eq_comap_trunc (hz : IsIntegerStep z R) (he : 2 * R ≤ e) : coefficientStepSpace z R e = (jetStepSpace z R).comap2 (trunc K (2 * R) e) := by
  have trunc_action_eq_restrict : ∀ x : Fin e → M.W, matrixAction M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    matrixAction_of_selection_entries _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine ext2 fun x => ?_
  rw [mem_comap2, trunc_action_eq_restrict, coefficientStepSpace, jetStepSpace, mem_productSub_iff, mem_productSub_iff]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact mem_top2 _

theorem branchSpace_eq_comap_jet {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : IsIntegerStep z R)
    (he : 2 * R ≤ e) : branchSpace g z R e = (jetStepSpace z R).comap2 (truncatedSymPowMatrix a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← comap_branchSpace_mul hγ, truncatedSymPowMatrix, ← comap_comap2, ← stepSpace_eq_comap_trunc hz he, ← branchSpace_one,
    branchSpace_eq_of_first_row_proportional (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data2 M k}

theorem sections_eq_iInf_branchSpace (D : Data2 M k) (e : ℕ) : D.sectionSpace e = ⨅ v, branchSpace (D.g v) (D.z v) (D.R v) e := rfl

theorem sections_eq_of_first_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.sectionSpace e = D.sectionSpace e := by
  rw [sections_eq_iInf_branchSpace, sections_eq_iInf_branchSpace, hz, hR]
  exact iInf_congr fun v => branchSpace_eq_of_first_row_proportional (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem adapted_eval_eq_of_first_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.IsAdapted p) :
    D'.IsAdapted p ∧ D'.eval2 p = D.eval2 p := by
  have hp' : D'.IsAdapted p := ⟨hp.1, fun v => by rw [Data2.formValue, hg]; exact hp.2 v⟩
  refine ⟨hp', Filtration2.ext (funext fun a => ?_)⟩
  have idx : D'.stepIndex a = D.stepIndex a := by rw [Data2.stepIndex, Data2.totalRadius, hR]; rfl
  rw [D'.eval_step_eq_map hp', D.eval_step_eq_map hp, sections_eq_of_first_rows_eq hg hz hR, idx]

theorem sections_eq_inf_last_branchSpace (D : Data2 M (k + 1)) (D₀ : Data2 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.sectionSpace e = D₀.sectionSpace e ⊓ branchSpace (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have hBranchSpaceEq : ∀ v, branchSpace (D₀.g v) (D₀.z v) (D₀.R v) e = branchSpace (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact branchSpace_eq_of_first_row_proportional (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [sections_eq_iInf_branchSpace, sections_eq_iInf_branchSpace]
  simp only [hBranchSpaceEq]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem mass_sections_of_twice_radius_le (D : Data2 M k) (he : 2 * D.totalRadius ≤ e) :
    FiniteRankModel.relativeDimension (D.sectionSpace e) = (e - 2 * D.totalRadius) * M.mass2 + ∑ v, ((D.z v).firstMoment + D.R v * M.mass2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.dim_sections_shift]
  push_cast
  ring

theorem mass_jetStepSpace (hz : IsIntegerStep z R) : FiniteRankModel.relativeDimension (jetStepSpace z R) = z.firstMoment + R * M.mass2 := by
  rw [jetStepSpace, size_productSub, hz.firstMoment_add_eq_step_sum, ← Fin.sum_univ_eq_sum_range fun i => FiniteRankModel.relativeDimension (z.step (R - i))]

end FourPointHeights
end AuxiliaryTheory
