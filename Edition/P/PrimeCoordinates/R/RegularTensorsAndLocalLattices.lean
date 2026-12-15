/- Reading edition
Develops closure, base-change, and dual-contraction properties for regular tensor
submodules and specialization at affine points, and defines local filtered lattices
together with global rational sections.
-/

module

public import P.PrimeCoordinates.R.RegularRationalFunctions

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tmul_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ CoordPolynomial s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regularTensorSubmodule s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem map_mem_of_mem_regularTensor {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ CoordPolynomial s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regularTensorSubmodule s S) : f w ∈ N := by
  have : regularTensorSubmodule s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem smul_mem_regularTensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ CoordPolynomial s) {w}
    (hw : w ∈ regularTensorSubmodule s S) : r • w ∈ regularTensorSubmodule s S :=
  map_mem_of_mem_regularTensor (r • LinearMap.id) _ (fun _ hr' _ hx => tmul_mem_regular_tensor (mul_mem hr hr') hx) hw

theorem baseChange_mem_regularTensor {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regularTensorSubmodule s S) : f.baseChange (RatFunc K) w ∈ regularTensorSubmodule s S' :=
  map_mem_of_mem_regularTensor _ _ (fun _ hr x hx => tmul_mem_regular_tensor hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem co_tmul (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem coeff_mem_of_mem_real_span {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regularTensorSubmodule s S) :
    co φ w ∈ CoordPolynomial s :=
  map_mem_of_mem_regularTensor (co φ) (Subalgebra.toSubmodule (CoordPolynomial s))
    (fun r hr x _ => co_tmul φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem co_sum_tmul {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, right_base_of_compatible_forms (f j) ⊗ₜ x j) = right_base_of_compatible_forms (∑ j, φ (x j) • f j) := by
  simp only [map_sum, co_tmul, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem specializesTo_zero (c : K) : SpecializesTo c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem specializesTo_add (h : SpecializesTo c w x) (h' : SpecializesTo c w' x') : SpecializesTo c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem specializesTo_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, SpecializesTo c (w j) (x j)) : SpecializesTo c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specializesTo_zero c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact specializesTo_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem mem_regularTensor_of_specializesTo (h : SpecializesTo c w x) : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tmul_mem_regular_tensor (one_mem _) trivial) (smul_mem_regularTensor (xSubC_mem_regularSubalgebra c c) hu)
theorem specializesTo_poly_smul (p : K[X]) (h : SpecializesTo c w x) : SpecializesTo c (right_base_of_compatible_forms p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : right_base_of_compatible_forms p = RatFunc.C (p.eval c) + wittVariables c * right_base_of_compatible_forms q := by
    rw [← algebraMap_X_sub_C, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := mem_regularTensor_of_specializesTo h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + right_base_of_compatible_forms q • w, add_mem (Submodule.smul_mem _ _ hu) (smul_mem_regularTensor (algebraMap_mem_regularSubalgebra c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (wittVariables c) (p.eval c), ← smul_add, ← e]
theorem specializesTo_poly_tmul (c : K) (p : K[X]) (x : W) : SpecializesTo c (right_base_of_compatible_forms p ⊗ₜ[K] x) (p.eval c • x) := by
  have := specializesTo_poly_smul p (⟨0, zero_mem _, by simp⟩ : SpecializesTo c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem specializesTo_xSubC_smul_zero (hw : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W)) : SpecializesTo c (wittVariables c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem specializesTo_baseChange (f : Module.End K W) (h : SpecializesTo c w x) : SpecializesTo c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, baseChange_mem_regularTensor (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def logBalancedWordCount (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ CoordPolynomial (c : OnePoint K), ∃ x ∈ z a, w = wittVariables c ^ (-a) • r ⊗ₜ x}

section logBalancedWordCount
variable {c : K} {z z' : ℤ → Submodule K W}
theorem tmul_mem_localLattice (a : ℤ) {r : RatFunc K} (hr : r ∈ CoordPolynomial (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    wittVariables c ^ (-a) • r ⊗ₜ x ∈ logBalancedWordCount c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem zpow_smul_mem_localLattice (a : ℤ) {u} (hu : u ∈ regularTensorSubmodule (c : OnePoint K) (z a)) : wittVariables c ^ (-a) • u ∈ logBalancedWordCount c z :=
  map_mem_of_mem_regularTensor (wittVariables c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => tmul_mem_localLattice a hr hx) hu
theorem map_mem_of_mem_localLattice {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ CoordPolynomial (c : OnePoint K), ∀ x ∈ z a, wittVariables c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ logBalancedWordCount c z) :
    f w ∈ N := by
  have : logBalancedWordCount c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem baseChange_mem_localLattice (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ logBalancedWordCount c z) :
    f.baseChange (RatFunc K) w ∈ logBalancedWordCount c z' :=
  map_mem_of_mem_localLattice _ _ (fun a _ hr x hx => tmul_mem_localLattice a hr (hf a x hx)) hw
theorem xSubC_pow_smul_mem_regularTensor {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ logBalancedWordCount c z) :
    wittVariables c ^ R • w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W) := by
  refine map_mem_of_mem_localLattice (wittVariables c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (xSubC_ne_zero c)]
    exact smul_mem_regularTensor (xSubC_zpow_mem_regularSubalgebra c (by omega)) (tmul_mem_regular_tensor hr trivial)
theorem xSubC_zpow_mul_co_mem_regular (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ logBalancedWordCount c z) : wittVariables c ^ (a - 1) * co φ w ∈ CoordPolynomial (c : OnePoint K) := by
  refine map_mem_of_mem_localLattice (wittVariables c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (CoordPolynomial c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (xSubC_ne_zero c), co_tmul]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (CoordPolynomial _).mul_mem (xSubC_zpow_mem_regularSubalgebra c (by omega)) ((CoordPolynomial _).smul_mem hr _)
end logBalancedWordCount

structure coefficientSpace {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ logBalancedWordCount (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regularTensorSubmodule (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regularTensorSubmodule OnePoint.infty (⊤ : Submodule K W)

namespace coefficientSpace
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem lower_left_trace_eq_zero (h : coefficientSpace b z c w) (hc : c' ≤ c) : coefficientSpace b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := smul_mem_regularTensor (X_zpow_mem_infty (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem baseChange2 (h : coefficientSpace b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    coefficientSpace b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChange_mem_localLattice f (hf v) (h.node v),
    fun s hs => baseChange_mem_regularTensor (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChange_mem_regularTensor (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end coefficientSpace
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | coefficientSpace b z c w}

end AuxiliaryTheory.PrimeCoordinates.RationalSections
