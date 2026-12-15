/- Reading edition
Defines the residue count between sequences of subobjects, proves its triangle and
additivity properties, and packages a degree-compatible limit structure whose existence
follows from completing the induced measured system.
-/

module
public import P.Auxiliary.Q.QuotientTowerImageSubmodules
public import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleTheory
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {M : MeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iInf_eq_of_antitone_eventually_eq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def residueCount (A B : ℕ → M.toSubmoduleModel.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubmoduleModel.Sub ι}

theorem limLocalRel_eq_zero_of_cofinal (h : ∀ q, ∃ q', A q' ≤ B q) : residueCount M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.rel_eq_zero_of_le hq).le)

theorem limLocalRel_congr {A' B' : ℕ → M.toSubmoduleModel.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : residueCount M A B = residueCount M A' B' :=
  iSup_congr fun q => iInf_eq_of_antitone_eventually_eq (fun _ _ h => M.rel_mono_left (hA h) _)
    (fun _ _ h => M.rel_mono_left (hA' h) _) q (h q)

theorem limLocalRel_triangle2 (A B C : ℕ → M.toSubmoduleModel.Sub ι) : residueCount M A C ≤ residueCount M A B + residueCount M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (residueCount M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.rel_triangle _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = residueCount M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem residue_count_add (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : residueCount M A C = residueCount M A B + residueCount M B C := by
  refine le_antisymm (limLocalRel_triangle2 A B C) ?_
  unfold residueCount
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.rel_anti_right (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.rel_anti_right (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_refl _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_refl]
    congr 1
    exact M.rel_eq_of_inf_eq (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.rel_mono_left (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.rel_mono_left (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toSubmoduleModel.Sub Unit} (hP : Antitone P)

theorem isMeasuredSystem_limLocalRel : IsMeasuredSystem (rankStructure hP) fun S T => residueCount M (tow hP S) (tow hP T) where
  rel_eq_zero_of_le h := limLocalRel_eq_zero_of_cofinal fun q => ⟨q, tow_mono hP h q⟩
  rel_refl S T := by
    have hS := (tow_isTower hP S).anti
    rw [funext (tow_inf hP S T)]
    exact limLocalRel_congr hS hS fun q q' h => M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := residue_count_add (tow_isTower hP _).anti (tow_isTower hP _).anti (tow_isTower hP _).anti
    (tow_mono hP hCB) (tow_mono hP hBA)
  rel_map t S T := by
    have hS := (tow_isTower hP S).anti
    have hT := (tow_isTower hP T).anti
    rw [funext (tow_map_sup hP t S T), funext (tow_comap hP t T)]
    refine (limLocalRel_congr hS (fun _ _ h => sup_le_sup (SubmoduleModel.Sub.map_mono2 t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.rel_sup_left, ← M.rel_sup_eq_right_of_le (hT h), sup_comm]

variable (M P) in
structure DegreeCompatible where
  N : StrictMeasuredSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubmoduleModel.Sub ι) → N.toSubmoduleModel.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleModel.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = residueCount M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubmoduleModel.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleModel.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubmoduleModel.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleModel.Sub ι}, IsTower P A → IsTower P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubmoduleModel.Sub κ}, IsTower P B →
    lim (fun q => (B q).comap2 t) = (lim B).comap2 t

open Classical in
def mk' (A : ℕ → M.toSubmoduleModel.Sub ι) : (rankStructure hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem coe_mk_of_antitone (hA : Antitone A) : (mk' hP A).1 = towerImage P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem mk_eq_of_towerImage_eq {S : (rankStructure hP).Sub ι} (hA : Antitone A) (h : towerImage P A = S.1) : mk' hP A = S :=
  Subtype.ext ((coe_mk_of_antitone hP hA).trans h)

include hP in
theorem exists_measurable_rep : Nonempty (DegreeCompatible M P) := by
  obtain ⟨N, φ, hφ⟩ := (MeasuredSystem.of_dist_le2 (rankStructure hP) _ (isMeasuredSystem_limLocalRel hP)).exists_strict_preserving_rel
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show residueCount M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (tow_eq_sup_pow hP (coe_mk_of_antitone hP hA).symm), funext (tow_eq_sup_pow hP (coe_mk_of_antitone hP hB).symm)]
    refine limLocalRel_congr (isTower_sup_pow hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.rel_sup_eq_right_of_le ((SubmoduleModel.Sub.pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mk_eq_of_towerImage_eq (S := ⊥) hP antitone_const (towerImage_bot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mk_eq_of_towerImage_eq (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [towerImage_sup, ← coe_mk_of_antitone hP hA, ← coe_mk_of_antitone hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mk_eq_of_towerImage_eq (S := (mk' hP A).map t) hP (fun _ _ h => SubmoduleModel.Sub.map_mono2 t (hA h))
      (by rw [towerImage_map, ← coe_mk_of_antitone hP hA]; rfl), φ.mapComm]
  · intro ι _ A B hA hB
    rw [mk_eq_of_towerImage_eq (S := mk' hP A ⊓ mk' hP B) hP (hA.inf2 hB).anti
      (by rw [towerImage_inf hA hB, ← coe_mk_of_antitone hP hA.anti, ← coe_mk_of_antitone hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mk_eq_of_towerImage_eq (S := (mk' hP B).comap2 t) hP (hB.comap2 t).anti
      (by rw [towerImage_comap t hB, ← coe_mk_of_antitone hP hB.anti]; rfl), φ.comapComm]

namespace DegreeCompatible
variable (r : DegreeCompatible M P)

theorem normalized_volume_limit_le (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_rel_zero_of_lim_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.rel_mono_left (hA h) _

theorem lim_le_of_cofinal_mod_pow (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (limLocalRel_eq_zero_of_cofinal h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_cofinal_mod_pow hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.lim_le_of_cofinal_mod_pow hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.lim_le_of_cofinal_mod_pow hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem sup_pow_eq_self (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_cofinal_mod_pow (isTower_sup_pow hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (isTower_sup_pow hP hA).anti fun _ => le_sup_left)
end DegreeCompatible

end AuxiliaryTheory.SubmoduleTheory
