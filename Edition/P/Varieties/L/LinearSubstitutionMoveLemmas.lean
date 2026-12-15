/- Reading edition
Proves basic lemmas on transporting polynomial ideals along invertible linear
substitutions, covering membership, saturation, points, tangent spaces and nondegeneracy,
then assembles them into the move laws from substitution laws.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties2

namespace form_line_reduction

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : Poly2 N A →+* Poly2 N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : Poly2 N A →ₐ[A] Poly2 N A).toRingHom

lemma sig_eq_subst (M : Matrix (Fin N) (Fin N) A) (F : Poly2 N A) : sig M F = SmoothHypersurfaces2.subst M F := rfl

lemma sig_C (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [sig_eq_subst, SmoothHypersurfaces2.subst, aeval_C]
  rfl

lemma subst_X2 (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    SmoothHypersurfaces2.subst M (X l : Poly2 N A) = ∑ j, C (M l j) * X j := by
  simp [SmoothHypersurfaces2.subst]

lemma move_eq_map_sig (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (M M' : Matrix (Fin N) (Fin N) A) (F : Poly2 N A) :
    SmoothHypersurfaces2.subst M' (SmoothHypersurfaces2.subst M F) = SmoothHypersurfaces2.subst (M * M') F := (hSubst6 N A F).2.1 M M'

lemma subst_inv_subst (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (F : Poly2 N A) :
    SmoothHypersurfaces2.subst g⁻¹.val (SmoothHypersurfaces2.subst g.val F) = F := by
  rw [comp hSubst6, Units.mul_inv, (hSubst6 N A F).1]

lemma subst_subst_inv (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (F : Poly2 N A) :
    SmoothHypersurfaces2.subst g.val (SmoothHypersurfaces2.subst g⁻¹.val F) = F := by
  rw [comp hSubst6, Units.inv_mul, (hSubst6 N A F).1]

lemma mem_move_iff (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) (f : Poly2 N A) :
    f ∈ move g I ↔ SmoothHypersurfaces2.subst g⁻¹.val f ∈ I := by
  rw [move_eq_map_sig]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, sig_eq_subst, sig_eq_subst, subst_inv_subst hSubst6]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, sig_eq_subst] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [sig_eq_subst, subst_subst_inv hSubst6] at h2

lemma subst_mem_move_iff (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) (f : Poly2 N A) :
    SmoothHypersurfaces2.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [mem_move_iff hSubst6, subst_inv_subst hSubst6]

lemma move_one (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (I : Ideal (Poly2 N A)) : move 1 I = I := by
  ext f
  rw [mem_move_iff hSubst6, inv_one, Units.val_one, (hSubst6 N A f).1]

lemma move_move (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g h : GL (Fin N) A) (I : Ideal (Poly2 N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [mem_move_iff hSubst6, mem_move_iff hSubst6, mem_move_iff hSubst6, comp hSubst6, mul_inv_rev, Units.val_mul]

def colonIdeal {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma exists_pow_sum_mul_mem {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (colonIdeal I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ colonIdeal I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ colonIdeal I F := hr
  exact ⟨e, he⟩

lemma X_eq_sum_subst_inv (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (l : Fin N) :
    (X l : Poly2 N A) = ∑ j, C (g.val l j) * SmoothHypersurfaces2.subst g⁻¹.val (X j) := by
  calc (X l : Poly2 N A) = SmoothHypersurfaces2.subst g⁻¹.val (SmoothHypersurfaces2.subst g.val (X l)) := (subst_inv_subst hSubst6 g _).symm
    _ = _ := by
      rw [subst_X2]
      simp only [← sig_eq_subst, map_sum, map_mul, sig_C]

lemma saturation_move (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) :
    hom_isSaturated (move g I) = move g (hom_isSaturated I) := by
  ext f
  rw [mem_move_iff hSubst6 g (hom_isSaturated I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      SmoothHypersurfaces2.subst g⁻¹.val (X l) ^ e * SmoothHypersurfaces2.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [mem_move_iff hSubst6, ← sig_eq_subst, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * SmoothHypersurfaces2.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [X_eq_sum_subst_inv hSubst6 g l]
    exact exists_pow_sum_mul_mem I _ (fun j => SmoothHypersurfaces2.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [subst_X2]
    exact exists_pow_sum_mul_mem I _ X (fun j => C (g⁻¹.val l j)) h

lemma gen_subst_eq_move (g : GL (Fin N) A) {J : Type} (G : J → Poly2 N A) :
    gen (fun j => SmoothHypersurfaces2.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [move_eq_map_sig, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma move_map (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [move_eq_map_sig, move_eq_map_sig, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((hSubst6 N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma eval_subst4 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : Poly2 N A) : eval₂ φ x (SmoothHypersurfaces2.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [sig_C]
    · simp [sig_eq_subst, subst_X2, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : Poly2 N A →+* k => r F) h

lemma mulVec_ne_zero_iff {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma on_gen_subst_iff (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : On2 (move g I) φ x ↔ On2 I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold On2
  rw [← hu, mulVec_ne_zero_iff]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((subst_mem_move_iff hSubst6 g I f).2 hf)
    rwa [eval_subst4, ← hu] at this
  · rw [← subst_subst_inv hSubst6 g f, eval_subst4, ← hu]
    exact h _ ((mem_move_iff hSubst6 g I f).1 hf)

lemma directionalDeriv_subst (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : Poly2 N A) : ∑ i, eval₂ φ x (pderiv i (SmoothHypersurfaces2.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (SmoothHypersurfaces2.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (hSubst6 N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((hSubst6 N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mem_tangent_move_iff (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ tangent2 (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ tangent2 I φ ((g.val.map φ) *ᵥ x) := by
  simp only [tangent2, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((subst_mem_move_iff hSubst6 g I f).2 hf)
    rwa [directionalDeriv_subst hSubst6] at this
  · intro h f hf
    rw [← subst_subst_inv hSubst6 g f, directionalDeriv_subst hSubst6]
    exact h _ ((mem_move_iff hSubst6 g I f).1 hf)

lemma nondegenerate_move (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) (hI : IsNondegenerate3 I) :
    IsNondegenerate3 (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : On2 (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [on_gen_subst_iff hSubst6, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma homogeneousComponent_mul_homogeneous3 (c q : Poly2 N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma regular_move (hSubst6 : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (I : Ideal (Poly2 N A)) (hs : hom_isSaturated I = I)
    (hI : IsLinearlyNormal I) : IsLinearlyNormal (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → Poly2 N A, ∀ l, y l = SmoothHypersurfaces2.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → Poly2 N A, ∀ l, h l = SmoothHypersurfaces2.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((hSubst6 N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have hHomog : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (hSubst6 N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have hXEq : ∀ m, (X m : Poly2 N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact X_eq_sum_subst_inv hSubst6 g m
  have hCrossMem : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (mem_move_iff hSubst6 g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← sig_eq_subst, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ powExp : ℕ, (X m : Poly2 N A) ^ powExp ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨powExp, h0⟩ := exists_pow_sum_mul_mem (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨powExp, by rw [hXEq m]; simpa only [mul_one] using h0⟩
  choose powExp hENonneg using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, powExp m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have hXPowMem : ∀ m, (X m : Poly2 N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : powExp m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (powExp i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (hENonneg m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := Poly2 N A)).1 (hXPowMem m)
  obtain ⟨c', hCoeffEq⟩ : ∃ c' : Fin N → Fin N → Poly2 N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : Poly2 N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := homogeneousComponent_mul_homogeneous3 (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, hCoeffEq]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → Poly2 N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [hCoeffEq]; exact (homogeneousComponent_isHomogeneous _ _).mul (hHomog l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (hCrossMem l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨scaleFactor, hScaleSpec, hIsometryAux⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * scaleFactor ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * scaleFactor) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * scaleFactor) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * scaleFactor) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (hIsometryAux m))
  refine ⟨SmoothHypersurfaces2.subst g.val scaleFactor, (hSubst6 N A scaleFactor).2.2.1 g.val 1 hScaleSpec, fun l => ?_⟩
  have e1 : SmoothHypersurfaces2.subst g⁻¹.val (gg l - X l ^ e * SmoothHypersurfaces2.subst g.val scaleFactor) = h l - y l ^ e * scaleFactor := by
    rw [hh l, hy l]
    conv_rhs => rw [← subst_inv_subst hSubst6 g scaleFactor]
    simp only [← sig_eq_subst, map_sub, map_mul, map_pow]
  rw [mem_move_iff hSubst6, e1]
  exact hl l

end form_line_reduction

theorem moveLaws_of_substLaws : SmoothHypersurfaces2.SubstitutionLaws → MoveLaws := by
  intro hSubst6
  unfold MoveLaws
  intro N A _ I g
  exact ⟨form_line_reduction.move_one hSubst6 I, fun f => form_line_reduction.subst_mem_move_iff hSubst6 g I f, fun h => form_line_reduction.move_move hSubst6 g h I,
    form_line_reduction.saturation_move hSubst6 g I, fun J G => form_line_reduction.gen_subst_eq_move g G, fun B _ ψ => form_line_reduction.move_map hSubst6 g I ψ,
    fun k _ φ x => ⟨form_line_reduction.on_gen_subst_iff hSubst6 g I φ x, fun w => form_line_reduction.mem_tangent_move_iff hSubst6 g I φ x w⟩,
    form_line_reduction.nondegenerate_move hSubst6 g I, fun hs hI => form_line_reduction.regular_move hSubst6 g I hs hI⟩

end ProjectiveVarieties2
