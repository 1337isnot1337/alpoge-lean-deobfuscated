/- Reading edition
Counts fibres of coordinate maps on products of cyclic groups and bounds how often
additions wrap around a modulus. A union bound over σ then shows that wraparound events
have density at most T⁻⁹.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.WraparoundCounting

open ZeroEstimates AuxiliaryTheory


section Counting

theorem card_fiber_mul_eq_card_pi {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) [∀ i, NeZero (n i)] (i : ι)
    (z : ZMod (n i)) :
    (Finset.univ.filter fun f : (∀ j, ZMod (n j)) => f i = z).card * n i =
      Fintype.card (∀ j, ZMod (n j)) := by
  have h := Fintype.card_filter_piFinset_eq_of_mem (fun j => (Finset.univ : Finset (ZMod (n j)))) i
    (Finset.mem_univ z)
  rw [Fintype.piFinset_univ] at h
  rw [h, Fintype.card_pi]
  simp only [Finset.card_univ, ZMod.card]
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem card_filter_fst {U W : Type} [Fintype U] [Fintype W] (P : U → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : U × W => P p.1).card =
      (Finset.univ.filter P).card * Fintype.card W := by
  rw [← Finset.univ_product_univ, Finset.filter_product_left, Finset.card_product, Finset.card_univ]

theorem card_filter_snd {U W : Type} [Fintype U] [Fintype W] (P : W → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : U × W => P p.2).card =
      Fintype.card U * (Finset.univ.filter P).card := by
  rw [← Finset.univ_product_univ, Finset.filter_product_right, Finset.card_product, Finset.card_univ]

theorem card_wraparound_le_abs (N d : ℕ) [NeZero N] :
    (Finset.univ.filter fun z : ZMod N => N ≤ z.val + d).card ≤ d := by
  calc (Finset.univ.filter fun z : ZMod N => N ≤ z.val + d).card ≤ (Finset.Ico (N - d) N).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt z⟩
        · intro a _ b _ hab
          exact ZMod.val_injective N hab
    _ ≤ d := by
        rw [Nat.card_Ico]
        omega

theorem card_wraparound_uniform_le {U : Type} [Fintype U] {N : ℕ} [NeZero N] (g : U → ZMod N)
    (hg : ∀ z, (Finset.univ.filter fun u => g u = z).card * N = Fintype.card U) (d : ℕ) :
    (Finset.univ.filter fun u => N ≤ (g u).val + d).card * N ≤ d * Fintype.card U := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g)
    (t := Finset.univ.filter fun z : ZMod N => N ≤ z.val + d) (by
      intro u hu
      simpa using hu), Finset.sum_mul]
  calc _ = ∑ _z ∈ (Finset.univ.filter fun z : ZMod N => N ≤ z.val + d), Fintype.card U := by
        apply Finset.sum_congr rfl
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [← hg z, Finset.filter_filter]
        congr 2
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · intro h
          refine ⟨?_, h⟩
          rw [h]
          exact hz
    _ ≤ d * Fintype.card U := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_wraparound_le_abs N d)

theorem card_wraparound_prod_fst_le {U V : Type} [Fintype U] [Fintype V] {N M : ℕ} [NeZero N] (g : U → ZMod N)
    (hg : ∀ z, (Finset.univ.filter fun u => g u = z).card * N = Fintype.card U) (h : V → ℕ)
    (hh : ∀ v, h v ≤ M) :
    (Finset.univ.filter fun p : U × V => N ≤ (g p.1).val + h p.2).card * N ≤
      M * (Fintype.card U * Fintype.card V) := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_mul]
  calc _ = ∑ v, (Finset.univ.filter fun u => N ≤ (g u).val + h v).card * N := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _v : V, M * Fintype.card U := Finset.sum_le_sum fun v _ =>
        (card_wraparound_uniform_le g hg (h v)).trans (Nat.mul_le_mul_right _ (hh v))
    _ = M * (Fintype.card U * Fintype.card V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

theorem card_wraparound_prod_snd_le {U V : Type} [Fintype U] [Fintype V] {N M : ℕ} [NeZero N] (g : V → ZMod N)
    (hg : ∀ z, (Finset.univ.filter fun v => g v = z).card * N = Fintype.card V) (h : U → ℕ)
    (hh : ∀ u, h u ≤ M) :
    (Finset.univ.filter fun p : U × V => N ≤ (g p.2).val + h p.1).card * N ≤
      M * (Fintype.card U * Fintype.card V) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
  calc _ = ∑ u, (Finset.univ.filter fun v => N ≤ (g v).val + h u).card * N := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _u : U, M * Fintype.card V := Finset.sum_le_sum fun u _ =>
        (card_wraparound_uniform_le g hg (h u)).trans (Nat.mul_le_mul_right _ (hh u))
    _ = M * (Fintype.card U * Fintype.card V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

theorem scale_of_card_mul_le {c N M L : ℕ} {T : ℝ} (hM : 0 < M) (hc : c * N ≤ M * L)
    (hN : (M : ℝ) * T ^ 10 ≤ N) : (c : ℝ) * T ^ 10 ≤ L := by
  have hc' : (c : ℝ) * N ≤ M * L := by exact_mod_cast hc
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  refine le_of_mul_le_mul_left ?_ hM'
  calc (M : ℝ) * ((c : ℝ) * T ^ 10) = (c : ℝ) * ((M : ℝ) * T ^ 10) := by ring
    _ ≤ (c : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN hc0
    _ ≤ (M : ℝ) * (L : ℝ) := hc'

end Counting

section Union

theorem two_pow_thousandth_le_T {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have hTNonneg : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
  have hs : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]
    norm_num
  have h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) < 2 ^ (1000 : ℕ) :=
      pow_lt_pow_left₀ hlt hs0 (by norm_num)
    have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hlt' : sc.T < sc.T :=
      calc sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := hs.symm
        _ < 2 ^ (1000 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
    exact lt_irrefl _ hlt'
  calc 2 * sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (2 : ℕ) := by nlinarith
    _ ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ = sc.T := hs

theorem card_union_bad_events_le {σ P : Type} [Fintype σ] [Fintype P] {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (E : P → Prop) [DecidablePred E]
    (A B : σ → P → Prop) [∀ α, DecidablePred (A α)] [∀ α, DecidablePred (B α)]
    (hE : ∀ p, E p → ∃ α, A α p ∨ B α p) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ α, ((Finset.univ.filter (A α)).card : ℝ) * sc.T ^ 10 ≤ K)
    (hB : ∀ α, ((Finset.univ.filter (B α)).card : ℝ) * sc.T ^ 10 ≤ K) :
    ((Finset.univ.filter E).card : ℝ) ≤ (sc.T ^ 9)⁻¹ * K := by
  classical
  have hsub : Finset.univ.filter E ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter (A α) ∪ Finset.univ.filter (B α) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨α, hα⟩ := hE p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    exact ⟨α, hα⟩
  have hcard : (Finset.univ.filter E).card ≤
      ∑ α, ((Finset.univ.filter (A α)).card + (Finset.univ.filter (B α)).card) :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _))
  have hCardELeSumCards : ((Finset.univ.filter E).card : ℝ) ≤
      ∑ α, (((Finset.univ.filter (A α)).card : ℝ) + (Finset.univ.filter (B α)).card) := by
    exact_mod_cast hcard
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hsum : ((Finset.univ.filter E).card : ℝ) * sc.T ^ 10 ≤ Fintype.card σ * (2 * K) := by
    calc ((Finset.univ.filter E).card : ℝ) * sc.T ^ 10
        ≤ (∑ α, (((Finset.univ.filter (A α)).card : ℝ) + (Finset.univ.filter (B α)).card)) *
            sc.T ^ 10 := mul_le_mul_of_nonneg_right hCardELeSumCards (by positivity)
      _ = ∑ α, (((Finset.univ.filter (A α)).card : ℝ) * sc.T ^ 10 +
            (Finset.univ.filter (B α)).card * sc.T ^ 10) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ => add_mul _ _ _
      _ ≤ ∑ _α : σ, (K + K) := Finset.sum_le_sum fun α _ => add_le_add (hA α) (hB α)
      _ = Fintype.card σ * (2 * K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hCardMulLeTK : (Fintype.card σ : ℝ) * (2 * K) ≤ sc.T * K := by
    have := two_pow_thousandth_le_T hT
    nlinarith
  have hTNinthPos : (0 : ℝ) < sc.T ^ 9 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hTNinthPos]
  have hTTenthEq : sc.T ^ 10 = sc.T ^ 9 * sc.T := by ring
  have key : ((Finset.univ.filter E).card : ℝ) * sc.T ^ 9 * sc.T ≤ K * sc.T := by
    calc ((Finset.univ.filter E).card : ℝ) * sc.T ^ 9 * sc.T
        = ((Finset.univ.filter E).card : ℝ) * sc.T ^ 10 := by rw [hTTenthEq]; ring
      _ ≤ K * sc.T := by linarith
  exact le_of_mul_le_mul_right key hTPos

end Union

variable {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

theorem card_wraparound_pairs_le2 (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQOneScale : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (hqOnePrimeScaleLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      (sc.T ^ 9)⁻¹ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
  have hpos : ∀ α, 0 < q₁' α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  refine card_union_bad_events_le hT hσ _ (fun α p => q' α ≤ (p.1.1 α).val + (p.2.1 α).val)
    (fun α p => q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val) ?_ (by positivity) ?_ ?_
  · exact fun _ hp => hp
  · intro α
    have hc := card_wraparound_prod_fst_le (U := (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
      (V := (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (N := q' α) (M := q₁' α)
      (fun x => x.1 α) (fun z => by
        rw [card_filter_fst (fun f : ∀ β, ZMod (q' β) => f α = z), Fintype.card_prod,
          ← card_fiber_mul_eq_card_pi q' α z]
        ring) (fun y => (y.1 α).val) (fun y => (ZMod.val_lt _).le)
    exact_mod_cast scale_of_card_mul_le (hpos α) hc (hQOneScale α)
  · intro α
    have hY := card_wraparound_prod_snd_le (U := ∀ α, ZMod (q₁' α)) (V := ∀ α, ZMod (q₁ α)) (N := q₁ α)
      (M := q₁' α) (fun b => b α) (fun z => card_fiber_mul_eq_card_pi q₁ α z) (fun d => (d α).val)
      (fun d => (ZMod.val_lt _).le)
    have hc : (Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
          q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card * q₁ α ≤
        q₁' α * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
          Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
      rw [card_filter_snd (fun y : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)) =>
        q₁ α ≤ (y.2 α).val + (y.1 α).val), Fintype.card_prod (∀ α, ZMod (q₁' α))]
      have := Nat.mul_le_mul_left (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) hY
      nlinarith
    exact_mod_cast scale_of_card_mul_le (hpos α) hc (hqOnePrimeScaleLeqOne α)

theorem card_wraparound_pairs_le_swap (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQOneScale : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (hqOnePrimeScaleLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      (sc.T ^ 9)⁻¹ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
  have hpos : ∀ α, 0 < q₁' α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  refine card_union_bad_events_le hT hσ _ (fun α p => q' α ≤ (p.1.2 α).val + (p.2.2 α).val)
    (fun α p => q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val) ?_ (by positivity) ?_ ?_
  · exact fun _ hp => hp
  · intro α
    have hc := card_wraparound_prod_fst_le (U := (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
      (V := (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (N := q' α) (M := q₁' α)
      (fun x => x.2 α) (fun z => by
        rw [card_filter_snd (fun f : ∀ β, ZMod (q' β) => f α = z), Fintype.card_prod,
          ← card_fiber_mul_eq_card_pi q' α z]
        ring) (fun y => (y.2 α).val) (fun y => (ZMod.val_lt _).le)
    exact_mod_cast scale_of_card_mul_le (hpos α) hc (hQOneScale α)
  · intro α
    have hY := card_wraparound_prod_fst_le (U := ∀ α, ZMod (q₁ α)) (V := ∀ α, ZMod (q₁' α)) (N := q₁ α)
      (M := q₁' α) (fun b => b α) (fun z => card_fiber_mul_eq_card_pi q₁ α z) (fun d => (d α).val)
      (fun d => (ZMod.val_lt _).le)
    have hc : (Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
          q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card * q₁ α ≤
        q₁' α * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
          Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
      rw [card_filter_snd (fun y : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)) =>
        q₁ α ≤ (y.1 α).val + (y.2 α).val), Fintype.card_prod (∀ α, ZMod (q₁ α))]
      have := Nat.mul_le_mul_left (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) hY
      nlinarith
    exact_mod_cast scale_of_card_mul_le (hpos α) hc (hqOnePrimeScaleLeqOne α)

end ZetaTheory.PrimePowerApproximation.WraparoundCounting
