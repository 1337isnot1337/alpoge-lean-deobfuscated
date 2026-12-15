/- Reading edition
Combines a bounded return time for embeddings with inertia and degree hypotheses to obtain
a scalar power of the comparison matrix with exponent 6m for 1 ≤ m ≤ d.
-/

module
public import P.Consequences.S.ScalarPowersOfTwistedMatrixProducts
public import P.Consequences.S.ScalarSixthPowerOfFrameInertia
public import P.Consequences.F.FrameCompositionUpToSign
public import P.Consequences.G.GaloisTransportOfCompatibleMatrices
public import P.Consequences.G.GaloisTransportOfAffineCompatibility
public import P.Consequences.A.AffineGeneratorDeterminantBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def embeddingIterate (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma embedding_iterate_zero (s : L ≃ₐ[ℚ] L) (a : F →+* L) : embeddingIterate s a 0 = a := by
  ext x; simp [embeddingIterate]

omit [NumberField F] in
private lemma comp_embedding_iterate (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (embeddingIterate s a n) = embeddingIterate s a (n + 1) := by
  ext x; simp [embeddingIterate, pow_succ']

private lemma exists_embedding_return_le_degree {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ embeddingIterate s a m = a := by
  have key : ∀ i j : ℕ, i < j → embeddingIterate s a i = embeddingIterate s a j → embeddingIterate s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [embeddingIterate, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => embeddingIterate s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma inertia_condition_pow {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma reverse_list_prod_succ {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma affine_compatible_one (τ : ℍ) : IsMobiusTransform 1 τ τ := ⟨by simp, by simp⟩

private lemma det_mod_p_ne_zero_of_pos_of_lt {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem exists_scalar_inertia_comparison_pow {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (hNoCM2 : NoComplexMultiplication W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (hPLarge3 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hCompat88 : IsMobiusTransform X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, IsMobiusTransform X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : projectiveVanishingOrder w (6 * p : L) = 0)
    (hValLe35 : 0 ≤ projectiveVanishingOrder w (a (jInv2 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ IsScalarMatrix (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := embeddingIterate s a with he
  have e0 : e 0 = a := embedding_iterate_zero s a
  have etale_comp2 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => comp_embedding_iterate s a n
  have e1 : e 1 = b := by
    have h := etale_comp2 0
    rw [e0, hsab] at h
    exact h.symm
  have hLatticeMul : ∀ i, ∀ α : ℂ, (∀ ω ∈ (periodPairOf (f.τ (e i))).lattice, α * ω ∈ (periodPairOf (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => frame_lattice_multiplier_is_integer f hΔ hNoCM2 (e i) hα
  have hExistsCompat : ∀ i, ∃ X, IsMobiusTransform X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact hCompat88⟩
    | succ i ih =>
      have h := exists_affine_compatible_comp_aut f hΔ s _ _ ih
      rwa [etale_comp2, etale_comp2] at h
  choose G hG hKeyG using fun i => exists_primitive_compatible (hLatticeMul i) (hExistsCompat i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have hZCompat : ∀ i, IsMobiusTransform (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, IsMobiusTransform X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨hCompat88, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, hKeyG i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := affine_generator_det_le_degree_bound hB f hΔ hNoCM2 hd (e i) (e (i + 1)) (hZCompat i).1 (hZCompat i).2
    refine det_mod_p_ne_zero_of_pos_of_lt (hZCompat i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => frame_s_det_ne_zero f s (e i)
  have hTwistRelation : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (hZCompat (i + 1)).1
    have h2 := (hZCompat (i + 1)).2
    rw [← etale_comp2, ← etale_comp2] at h1 h2
    obtain ⟨k, hk⟩ := galois_transport_compatible_matrix f hΔ hj hj' hp s (e i) (e (i + 1)) (hZCompat i).1 h2
    exact ⟨k, hk⟩
  choose k hk using hTwistRelation
  obtain ⟨m, hm1, hmSpec, hem⟩ := exists_embedding_return_le_degree hd s a
  refine ⟨m, hm1, hmSpec, ?_⟩
  have hProdCompat : ∀ n, IsMobiusTransform (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using affine_compatible_one (f.τ (e 0))
    | succ n ih =>
      rw [reverse_list_prod_succ Z n]
      exact affine_compatible_mul ih (hZCompat n).1
  have hProdProp : IsScalarMatrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := hProdCompat m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := self_compatible_scalar (hLatticeMul 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have hProdEq : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hProdEq, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, hEpsBound21⟩ := ih
      obtain ⟨δ, hδ, hDeltaSpec⟩ := frame_mul_eq_up_to_sign f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', hDeltaSpec, reverse_list_prod_succ T n, hEpsBound21, mul_smul_comm, smul_smul]
        rfl
  have hP : IsScalarMatrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, hEpsBound21⟩ := hS m hm1
    have hApplied := frame_s_pow_six_scalar_of_inertia f hp w (s ^ m) a hem hw hValLe35 (inertia_condition_pow hs m)
    rw [hEpsBound21, smul_pow] at hApplied
    rcases hε with rfl | rfl
    · simpa using hApplied
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using hApplied
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := adjugate_power_scalar m T Y (fun i => (k i : ZMod p)) hT hY hrel hProdProp hP
  simpa [Y, Z, T, e0] using this

end ArithmeticResults.DegreeTheory
