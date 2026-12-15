/- Reading edition
Builds finite weighted families of Laurent series closed under multiplication, extends
them by adjoining roots of monic pair relations, and uses the resulting generating family
with an eigenvalue order bound to derive the cutoff bound.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

variable {L : Type} [Field L]

private def IsPoleBounded (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma isPoleBounded_zero (d : ℤ) : IsPoleBounded d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma IsPoleBounded.add {d : ℤ} {c c' : L⸨X⸩} (h : IsPoleBounded d c) (h' : IsPoleBounded d c') :
    IsPoleBounded d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma IsPoleBounded.neg2 {d : ℤ} {c : L⸨X⸩} (h : IsPoleBounded d c) : IsPoleBounded d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma IsPoleBounded.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : IsPoleBounded d c) :
    IsPoleBounded d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma IsPoleBounded.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : IsPoleBounded d c) (h' : IsPoleBounded d' c') :
    IsPoleBounded (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨hqSpec, hqAux⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma IsPoleBounded.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : IsPoleBounded d c) :
    IsPoleBounded d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma isPoleBounded_single (k : ℕ) (r : L) :
    IsPoleBounded k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma isPoleBounded_one : IsPoleBounded 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def IsWeightedSpan {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, IsPoleBounded (d - w i) (c i)

private def IsWeightedMulClosed {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, IsWeightedSpan m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma isWeightedSpan_zero (d : ℤ) : IsWeightedSpan m w d 0 := by
  exact ⟨0, by simp, fun _ => isPoleBounded_zero _⟩

private lemma IsWeightedSpan.add {d : ℤ} {z z' : L⸨X⸩} (h : IsWeightedSpan m w d z)
    (h' : IsWeightedSpan m w d z') : IsWeightedSpan m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma IsWeightedSpan.neg2 {d : ℤ} {z : L⸨X⸩} (h : IsWeightedSpan m w d z) :
    IsWeightedSpan m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).neg2⟩

private lemma IsWeightedSpan.sub2 {d : ℤ} {z z' : L⸨X⸩} (h : IsWeightedSpan m w d z)
    (h' : IsWeightedSpan m w d z') : IsWeightedSpan m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg2

private lemma IsWeightedSpan.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : IsWeightedSpan m w d z) :
    IsWeightedSpan m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma IsWeightedSpan.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : IsWeightedSpan m w d z) :
    IsWeightedSpan m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma IsWeightedSpan.weighted_sum3 {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, IsWeightedSpan m w d (z k)) : IsWeightedSpan m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedSpan_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma IsWeightedSpan.bounded_mul70 {a d : ℤ} {p z : L⸨X⸩} (hp : IsPoleBounded a p)
    (hz : IsWeightedSpan m w d z) : IsWeightedSpan m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma isWeightedSpan_generator (i : ι) : IsWeightedSpan m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using isPoleBounded_one
  · rw [Pi.single_eq_of_ne hj]
    exact isPoleBounded_zero _

private lemma IsWeightedSpan.mul (hm : IsWeightedMulClosed m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : IsWeightedSpan m w d z) (hz' : IsWeightedSpan m w d' z') :
    IsWeightedSpan m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine IsWeightedSpan.weighted_sum3 _ _ fun i _ => IsWeightedSpan.weighted_sum3 _ _ fun j _ => ?_
  have h := IsWeightedSpan.bounded_mul70 ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma IsWeightedSpan.pow (hm : IsWeightedMulClosed m w) (h1 : IsWeightedSpan m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : IsWeightedSpan m w d z) (n : ℕ) :
    IsWeightedSpan m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (IsWeightedSpan.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure WeightedFamily (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  mulMem : IsWeightedMulClosed m w
  one_mem : IsWeightedSpan m w 0 1

attribute [local instance] WeightedFamily.fintype

private def WeightedFamily.IsWeighted (F : WeightedFamily L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  IsWeightedSpan F.m F.w d z

private lemma exists_singleton_family :
    ∃ F : WeightedFamily L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.IsWeighted k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : IsWeightedSpan (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using isPoleBounded_one⟩
  refine ⟨WeightedFamily.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using isPoleBounded_single k 1⟩

private lemma IsWeightedSpan.weighted_sum_mul {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, IsPoleBounded (d - e k) (c k))
    (hy : ∀ k ∈ s, IsWeightedSpan m w (e k) (y k)) : IsWeightedSpan m w d (∑ k ∈ s, c k * y k) := by
  refine IsWeightedSpan.weighted_sum3 s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).bounded_mul70 (hc k hk)
  rwa [sub_add_cancel] at this

private def extendedBasis {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def extendedWeight4 {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma IsWeightedSpan.mul_pow_extended {d : ℤ} {z : L⸨X⸩} (hz : IsWeightedSpan m w d z) {k : ℕ}
    (hk : k < a) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * extendedBasis m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [extendedBasis, mul_assoc]
  rw [hsum]
  refine IsWeightedSpan.weighted_sum_mul _ (fun i => ((extendedWeight4 w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => extendedBasis m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => isWeightedSpan_generator _)
  simp only [extendedWeight4]
  push_cast
  ring

private lemma IsWeightedSpan.weighted_rescale (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : IsWeightedSpan m w d z) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) d z := by
  simpa using hz.mul_pow_extended (v := v) (b := b) ha

private lemma IsWeightedSpan.mul_extended (hm : IsWeightedMulClosed m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : IsWeightedSpan m w d p) (hz : IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) d' z) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have hValLe7 : ∀ q : ι × Fin a,
      p * (c q * extendedBasis m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [extendedBasis]
    ring
  simp only [hValLe7]
  refine IsWeightedSpan.weighted_sum_mul _ (fun q => d + ((extendedWeight4 w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (IsWeightedSpan.mul hm hp (isWeightedSpan_generator q.1)).mul_pow_extended (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [extendedWeight4]
  push_cast
  ring

private lemma pow_mem_extended (hm : IsWeightedMulClosed m w) (h1 : IsWeightedSpan m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : IsWeightedSpan m w a u)
    (hP : IsMonicPairRelation a b u v P) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have hWitness : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [hWitness]
  refine IsWeightedSpan.sub2 ?_ ?_
  · have := (IsWeightedSpan.pow hm h1 hu b).weighted_rescale (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine IsWeightedSpan.weighted_sum3 _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (IsWeightedSpan.pow hm h1 hu (n 0)).mul_pow_extended (v := v) (b := b) hn1
    refine IsWeightedSpan.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma IsWeightedSpan.mul_root_extended (hm : IsWeightedMulClosed m w) (h1 : IsWeightedSpan m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : IsWeightedSpan m w a u)
    (hP : IsMonicPairRelation a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) d z) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) (d + b) (v * z) := by
  have hva := pow_mem_extended hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have hValLe7 : ∀ q : ι × Fin a,
      v * (c q * extendedBasis m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [extendedBasis]
    ring
  simp only [hValLe7]
  refine IsWeightedSpan.weighted_sum_mul _ (fun q => ((extendedWeight4 w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := isWeightedSpan_generator (m := extendedBasis m v a) (w := extendedWeight4 w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [extendedWeight4]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := IsWeightedSpan.mul_extended     hm (isWeightedSpan_generator i) hva
    show IsWeightedSpan _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [extendedWeight4]
    rw [← hka]
    push_cast
    ring

private lemma IsWeightedSpan.pow_mul_extended (hm : IsWeightedMulClosed m w) (h1 : IsWeightedSpan m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : IsWeightedSpan m w a u)
    (hP : IsMonicPairRelation a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) d z) :
    IsWeightedSpan (extendedBasis m v a) (extendedWeight4 w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := IsWeightedSpan.mul_root_extended hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma WeightedFamily.exists_extension4 (F : WeightedFamily L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.IsWeighted a u) (hP : IsMonicPairRelation a b u v P) :
    ∃ F' : WeightedFamily L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.IsWeighted d z → F'.IsWeighted d z) ∧ F'.IsWeighted b v := by
  refine ⟨@WeightedFamily.mk L _ (F.ι × Fin a) inferInstance (extendedBasis F.m v a)
    (extendedWeight4 F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := IsWeightedSpan.pow_mul_extended F.mulMem F.one_mem ha hu hP l
      ((F.mulMem i j).mul_pow_extended (v := v) (b := b) hk)
    have he : extendedBasis F.m v a (i, ⟨k, hk⟩) * extendedBasis F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [extendedBasis]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [extendedWeight4]
    push_cast
    ring
  · exact F.one_mem.weighted_rescale ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact IsWeightedSpan.weighted_rescale ha hz
  · have := IsWeightedSpan.mul_root_extended F.mulMem F.one_mem ha hu hP (F.one_mem.weighted_rescale ha)
    show IsWeightedSpan _ _ _ _
    simpa using this

private lemma exists_family_first_stage {g : ℕ} (C : SaturatedFiltration L g) (hg : 0 < g) (hC : C.IsRecursivelyGenerated) :
    ∀ n ≤ 2 * g, ∃ F : WeightedFamily L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.IsWeighted (2 * g : ℕ) (C.f (2 * g)) ∧ F.IsWeighted (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.IsWeighted (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, hF0Card, hF0Mem⟩ := exists_singleton_family (L := L)
    have hu : F₀.IsWeighted (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact hF0Mem (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, hWitness⟩ := F₀.exists_extension4 ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, hWitness, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, hF0Card]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, affine_height_le_projection_add_const⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', hFRank, hsub, hWitness⟩ := F.exists_extension4 ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [hFRank, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (affine_height_le_projection_add_const h hh)
      · exact hWitness

private lemma exists_family_chain_stage {g : ℕ} (C : SaturatedFiltration L g) (hg : 0 < g) (hC : C.IsRecursivelyGenerated) :
    ∀ n ≤ 2 * g, ∃ F : WeightedFamily L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.IsWeighted (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.IsWeighted (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.IsWeighted j (C.f j) := by
  have affine_height_le_projection_add_const := exists_family_first_stage C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := affine_height_le_projection_add_const
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', hFRank, hsub, hWitness⟩ :=
      F.exists_extension4 (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [hFRank, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact hWitness

private lemma exists_family_all_generators {g : ℕ} (C : SaturatedFiltration L g) (hg : 0 < g) (hC : C.IsRecursivelyGenerated) :
    ∃ F : WeightedFamily L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.IsWeighted (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := exists_family_chain_stage C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.IsWeighted (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := IsWeightedSpan.sub2 (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact IsWeightedSpan.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact IsWeightedSpan.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact IsWeightedSpan.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have hProdMember : F.IsWeighted (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine IsWeightedSpan.mono ?_ (IsWeightedSpan.mul F.mulMem hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine IsWeightedSpan.sub2 hProdMember (IsWeightedSpan.weighted_sum3 _ _ fun k hk => IsWeightedSpan.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine IsWeightedSpan.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma card_mul_sq_le_ex_ex {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem cutoff_bound_of_order_bound : OrderBoundReduction := by
  intro hSetup L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := exists_family_all_generators C hg hC
  have hEntryMember : F.IsWeighted ((4 * g + 2) ^ 2 : ℕ) (C.combined_hypotheses i j) := by
    unfold SaturatedFiltration.combined_hypotheses
    refine IsWeightedSpan.sub2 ?_ (IsWeightedSpan.weighted_sum3 _ _ fun l hl => IsWeightedSpan.smul _ ?_)
    · refine IsWeightedSpan.mono ?_ (IsWeightedSpan.mul F.mulMem (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine IsWeightedSpan.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, IsWeightedSpan F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.combined_hypotheses i j * F.m k) := by
    intro k
    refine IsWeightedSpan.mono ?_ (IsWeightedSpan.mul F.mulMem hEntryMember (isWeightedSpan_generator k))
    push_cast
    omega
  choose A hA hMulEq21 using hmul
  have hExistsNonzero : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := hSetup L F.ι F.m F.w (C.combined_hypotheses i j) ((4 * g + 2) ^ 2) (Matrix.of A) hExistsNonzero
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := hMulEq21 k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.combined_hypotheses i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast card_mul_sq_le_ex_ex hcard

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
