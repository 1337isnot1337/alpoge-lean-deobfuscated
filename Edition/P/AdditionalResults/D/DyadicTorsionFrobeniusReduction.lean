/- Reading edition
Studies theta functions on rational characteristics through reduction modulo a prime.
Rescales by algebraic numbers to get nonvanishing reductions and proves Frobenius-type
proportionality of reduced level-four coordinates under torsion actions.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.Q.QuarticThetaBoundsAndNonvanishing
import P.AdditionalResults.D.DyadicThetaMatchingMatrices

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : ComplexSubfield}
  {ε : AlgNumbers →+* PadicAlgCl p} {E : ℚ → AlgNumbers} {θ θ' : RatCharSpace n → AlgNumbers} {Φ Φ' : GaloisTorsionAction L n} {τ : absoluteGaloisGroup L}

theorem exists_torsion_rep_of_dvd {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : RatCharSpace n} (h : m • a ∈ intLattice n) :
    ∃ (b : LayeredIndex n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : RatCharSpace n → k}, RiemannThetaRelations E θ →
      θ a = E s * θ (hpq2 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := TwistedTheta.mem_int_lattice_iff.1 (show (m * c) • a ∈ intLattice n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := TwistedTheta.exists_torsion_rep_mod z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.thetaRel.remaining_condition (hpq2 b) _ l)⟩

theorem nsmul_mem_of_map_eq {a a' : RatCharSpace n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ intLattice n) : N • a' ∈ intLattice n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem norm_embed_exp_eq_one (h : RiemannThetaRelations E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [TwistedTheta.constantCoeff_eq_one h.thetaRel]
    | succ N ih => rw [pow_succ, ih, ← h.thetaRel.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    TwistedTheta.char_two_mul_int h.thetaRel] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem exists_level_four_coord_ne_zero2 {k : Type} [Field k] {E : ℚ → k} {θ : RatCharSpace n → k} (h : RiemannThetaRelations E θ) (s : SubFamily θ) {a : RatCharSpace n}
    (d : hYBound8 a) : ∃ b, levelThetaCoord 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := TwistedTheta.mem_int_lattice_iff.1 (show 4 • l ∈ intLattice n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := TwistedTheta.exists_torsion_rep_mod four_ne_zero e
  have := h.thetaRel.remaining_condition (4 • a + hpq2 b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (TwistedTheta.ne_zero3 h.thetaRel _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring AlgNumbers} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem two_ne_zero_of_char_ne_two : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem exists_integral_rescale (h : RiemannThetaRelations E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : AlgNumbers} (m0 : m ≠ 0)
    (b : ∀ b : LayeredIndex n r, ‖ε (θ (hpq2 b) / m)‖ ≤ 1) : ∃ ϑ : RatCharSpace n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    two_ne_zero_of_char_ne_two (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := exists_torsion_rep_of_dvd z ((by norm_num : 2 ∣ 8).trans d) (TwistedTheta.nsmul_torsion_rep_mem two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, norm_embed_exp_eq_one h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem exists_frobenius_lift_image (f : ActsByResiduePower ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : AlgNumbers) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem reduction_pow_proportional {ι : Type} (q₀ : q ≠ 0) (f : ActsByResiduePower ε q τ.1) {x x' : ι → R} {κ : AlgNumbers}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have hKappaMem : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := exists_frobenius_lift_image hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, hKappaMem⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := exists_frobenius_lift_image hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, hKappaMem⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem reduced_coord_pow_proportional {e : ℚ → R} {ϑ : RatCharSpace n → R} {m : AlgNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : RiemannThetaRelations (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : SubFamily fun a => ρ (ϑ a))
    (c : IsThetaCompatibleAction E θ Φ) (q₀ : q ≠ 0) (f : ActsByResiduePower ε q τ.1) {a a' : RatCharSpace n} (d : hYBound8 a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, levelThetaCoord 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * levelThetaCoord 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : RatCharSpace n → LayeredIndex n 4 → R,
      (∀ a b, levelThetaCoord 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, levelThetaCoord 4 E θ a b = m * x a b :=
    ⟨fun a b => e (hyPolar (hpq2 b) (4 • a)) * ϑ (4 • a + hpq2 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [levelThetaCoord, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine reduction_pow_proportional hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using exists_level_four_coord_ne_zero2 k s d)
    (by simpa only [v] using exists_level_four_coord_ne_zero2 k s (d.imp fun j => nsmul_mem_of_map_eq u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem exists_rescale_nonvanishing_reduction (h : RiemannThetaRelations E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : IsNondegenerateTheta ε fun b : LayeredIndex n r => θ (hpq2 b)) :
    ∃ (m : AlgNumbers) (ϑ : RatCharSpace n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ HoldsOnEveryCoset fun b : LayeredIndex n r => ρ (ϑ (hpq2 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, hbZero⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := exists_integral_rescale hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact hbZero b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (hpq2 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem reduced_theta_structure {R : Subring AlgNumbers} {F : Type} [Field F] (ρ : R →+* F) (h : RiemannThetaRelations E θ) {e : ℚ → R} {ϑ : RatCharSpace n → R}
    {m : AlgNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    RiemannThetaRelations (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  RiemannThetaRelations.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : RiemannThetaRelations E θ) (c : IsThetaCompatibleAction E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : IsNondegenerateTheta ε fun b : LayeredIndex n r => θ (hpq2 b))
include h c t d z u

theorem fixes_two_power_torsion (f : ActsByResiduePower ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ε
  obtain ⟨m, ϑ, m0, hθ, hBound⟩ := exists_rescale_nonvanishing_reduction hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (norm_embed_exp_eq_one h s).le⟩
  have k := reduced_theta_structure ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_of_char_ne_two (F := F) t
  have s := k.specMapOfRingHom t' d z hBound
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, hwSpec, hw⟩ := reduced_coord_pow_proportional hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := torsion_card_eq_of_base_change k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, nsmul_mem_of_map_eq e'.symm hy⟩).1
    ⟨w, hwSpec, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end diagonalEqualizer.K

end
