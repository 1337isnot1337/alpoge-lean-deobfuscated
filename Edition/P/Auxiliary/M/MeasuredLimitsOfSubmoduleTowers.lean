/- Reading edition
Constructs a strict measured system realizing tower limits through a supremum of infima of
relative measures and characterizes order between limits.
-/

module

public import P.Auxiliary.Q.QuotientProductTowerSystem
public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.TowerCompletion
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {M : MeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iInf_eq_of_antitone_eventually_eq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def residueCount (A B : ℕ → M.toSubmoduleModel.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubmoduleModel.Sub ι}

theorem limLocalRel_eq_zero_of_cofinal (h : ∀ q, ∃ q', A q' ≤ B q) : residueCount M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_eq_zero_of_le hq).le)

theorem limLocalRel_congr {A' B' : ℕ → M.toSubmoduleModel.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : residueCount M A B = residueCount M A' B' :=
  iSup_congr fun q => iInf_eq_of_antitone_eventually_eq (fun _ _ h => M.rel_mono_left (hA h) _)
    (fun _ _ h => M.rel_mono_left (hA' h) _) q (h q)

theorem limLocalRel_triangle2 (A B C : ℕ → M.toSubmoduleModel.Sub ι) : residueCount M A C ≤ residueCount M A B + residueCount M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_triangle _ _ _)

theorem residue_count_add_modulus (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : residueCount M A C = residueCount M A B + residueCount M B C := by
  refine le_antisymm (limLocalRel_triangle2 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_anti_right _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_anti_right _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_mono_left (hA (le_max_right q n)) _))
  rw [← M.rel_sup_left (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_refl]
  exact add_le_add (M.rel_mono_left le_sup_left _)
    (M.rel_mono_left (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toSubmoduleModel.Sub Unit} (hP : Antitone P)

theorem isMeasuredSystem_limLocalRel : IsMeasuredSystem (rankStructure hP) fun S T => residueCount M (tow hP S) (tow hP T) where
  rel_eq_zero_of_le h := limLocalRel_eq_zero_of_cofinal fun q => ⟨q, tow_mono hP h q⟩
  rel_refl S T := limLocalRel_congr (tow_isTower hP S).anti (tow_isTower hP S).anti fun q q' h => by
    rw [tow_inf]
    exact M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 ((tow_isTower hP S).anti h)])
  rel_add {_ _ S T U} h h' := residue_count_add_modulus (tow_isTower hP S).anti (tow_isTower hP T).anti (tow_isTower hP U).anti
    (tow_mono hP h) (tow_mono hP h')
  rel_map t S T := limLocalRel_congr (tow_isTower hP _).anti (tow_isTower hP S).anti fun q q' h => by
    rw [tow_map_sup, tow_comap, sup_comm, M.rel_sup_eq_right_of_le ((tow_isTower hP T).anti h), M.rel_map_eq_rel_comap]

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

theorem coe_mk_of_antitone (hA : Antitone A) : (mk' hP A).1 = towerImage P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem exists_measurable_rep : Nonempty (DegreeCompatible M P) := by
  obtain ⟨N, φ, hφ⟩ := (MeasuredSystem.of_dist_le2 _ _ (isMeasuredSystem_limLocalRel hP)).exists_strict_preserving_rel
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (limLocalRel_congr (tow_isTower hP _).anti hA fun q q' h => ?_)
    rw [tow_eq_sup_pow hP (coe_mk_of_antitone hP hA).symm, tow_eq_sup_pow hP (coe_mk_of_antitone hP hB).symm, sup_comm,
      M.rel_sup_eq_right_of_le ((pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.app_bot]
    exact congrArg _ (Subtype.ext ((coe_mk_of_antitone hP antitone_const).trans (towerImage_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.app_sup]
    refine congrArg _ (Subtype.ext ?_)
    rw [val_sup, coe_mk_of_antitone hP hA, coe_mk_of_antitone hP hB, ← towerImage_sup]
    exact coe_mk_of_antitone hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.mapCompat]
    refine congrArg _ (Subtype.ext ?_)
    rw [val_map, coe_mk_of_antitone hP hA, coe_mk_of_antitone hP fun _ _ h => map_mono2 t (hA h), towerImage_map]
  · intro ι _ A B hA hB
    rw [← φ.app_inf]
    refine congrArg _ (Subtype.ext ?_)
    rw [val_inf, coe_mk_of_antitone hP hA.anti, coe_mk_of_antitone hP hB.anti, coe_mk_of_antitone hP (hA.inf2 hB).anti, towerImage_inf hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.comapComm]
    refine congrArg _ (Subtype.ext ?_)
    rw [val_comap, coe_mk_of_antitone hP hB.anti, coe_mk_of_antitone hP (hB.comap2 t).anti, towerImage_comap t hB]

namespace DegreeCompatible
variable (r : DegreeCompatible M P)

theorem normalized_volume_limit_le (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_rel_zero_of_lim_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_mono_left (hA h) _

theorem lim_le_of_cofinal_mod_pow (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (limLocalRel_eq_zero_of_cofinal h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_cofinal_mod_pow hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.lim_le_of_cofinal_mod_pow hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.lim_le_of_cofinal_mod_pow hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem sup_pow_eq_self (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_cofinal_mod_pow (isTower_sup_pow hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (isTower_sup_pow hP hA).anti fun _ => le_sup_left)
end DegreeCompatible

end AuxiliaryTheory.TowerCompletion
