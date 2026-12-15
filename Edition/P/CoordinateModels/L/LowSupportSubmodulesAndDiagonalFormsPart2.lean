/- Reading edition
Characterises vectors supported below an index d, shows supported group elements preserve
this submodule, and proves every finitely generated submodule over ℤ/p^{m+1}ℤ equals a
diagonal box for some group element.
-/

module
public import P.CoordinateModels.R.RestrictedCoordinateFormsPart2

@[expose] public section
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DiagonalGenerators
open PrimeCoordinates
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : LinearGroup p m} {d : ℕ} {a : LevelVector p m}

private def evalLinearMap (ι : ℕ ↪ ℕ) (ω : SampleDomain) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := coordForm ι a ω
  map_add' a b := congrFun (linear_form_add ι a b) ω
  map_smul' c a := congrFun (linear_form_smul ι c a) ω

theorem mem_low_iff : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem eq_sum_basis_of_mem_low (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • basisVector l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [basisVector, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact mem_low_iff.1 h k (by simpa using hk)

private theorem basis_vector_mem_low_of_supported (hg : finitaryLinearGroup.Support2 g d) (l : Fin d) : PrimeCoordinates.survives g l ∈ low p m d :=
  mem_low_iff.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem eval_eq_sum_transformed_basis (h : g.1.symm a ∈ low p m d) :
    coordForm ι a = fun ω => ∑ l : Fin d, g.1.symm a l * coordForm ι (PrimeCoordinates.survives g l) ω := by
  funext ω
  change evalLinearMap ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, eq_sum_basis_of_mem_low h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem map_mem_low_of_supported (hg : finitaryLinearGroup.Support2 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [eq_sum_basis_of_mem_low h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (basis_vector_mem_low_of_supported hg l)

variable [Fact p.Prime]

theorem low_eq_diagonal (hg : finitaryLinearGroup.Support2 g d) (hg' : finitaryLinearGroup.Support2 g⁻¹ d) :
    low p m d = diagonal2 g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_diagonal_iff fun _ => le_rfl]
  simp [← mem_low_iff]
  exact ⟨map_mem_low_of_supported hg', fun h => by simpa using map_mem_low_of_supported hg h⟩

theorem initial_coords_mutually_determined (hg : finitaryLinearGroup.Support2 g d) (hg' : finitaryLinearGroup.Support2 g⁻¹ d) :
    determinedBy (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives g l) ω) ∧
    determinedBy (fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives g l) ω) (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (eval_eq_sum_transformed_basis (ι := ι) (a := basisVector k) (basis_vector_mem_low_of_supported hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : coordForm ι (basisVector k : LevelVector p m) ω = coordForm ι (basisVector k : LevelVector p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : SampleDomain, (ω (digitIndex (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [coordForm, basisVector, linear_form_single_one, coord2, coord2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact linear_form_dependsOn_initial ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem exists_diagonal_of_fg {N : Condition p m} (h : N.FG) :
    ∃ (g : LinearGroup p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = diagonal2 g j := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := exists_nat_cutoff_of_le_atTop hd
  exact ⟨g, d, j, hj, rfl⟩

end AuxiliaryTheory.CoordinateModels.DiagonalGenerators
