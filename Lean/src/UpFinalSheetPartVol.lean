import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalStageTime
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpJetMarkPlaced
import ScalarFramePriorMarkerCost

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Old-track core band length sum `B_sig.old w y` for row `p_sel` and outer word `w`,
independent of the Piece 1 symbol `i_sym`. -/
def sheetOldVol
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (p_sel : Fin G) (w : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z) : ℝ :=
  (∑ g' : Gal(E/ℚ),
    (ordinary B.p (Fin.last (Fintype.card J_sym)) -
      symVol A y g' (Fin.last (Fintype.card J_sym)))) +
  ∑ r : Fin G,
    if r < p_sel then
      ∑ g' : Gal(E/ℚ),
        ((ordinary B.p (Fin.last (Fintype.card J_sym)) -
          symVol A y g' (Fin.last (Fintype.card J_sym))) +
          symVol A y g' (symOf B.e_rk (w r)))
    else 0

/-- Per-leaf `jointFactor` log bound against `(ordinary p last - symVol last) + symVol s`. -/
theorem log_abs_jointFactor_le_sum_gal
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) :
    (Fintype.card (Gal(E/ℚ)) : ℝ) * Real.log |(B.jointFactor y s : ℝ)| ≤
      ∑ g' : Gal(E/ℚ),
        ((ordinary B.p (Fin.last (Fintype.card J_sym)) -
          symVol A y g' (Fin.last (Fintype.card J_sym))) + symVol A y g' s) := by
  have hcard_gal : (Fintype.card (Gal(E/ℚ)) : ℝ) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hd_pos : (0 : ℝ) < Module.finrank ℚ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have halloc_w : ∀ (g' : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym)),
      (Module.finrank ℚ E : ℝ) * (∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i) =
        PrimeSplit.increment (ordinary B.p) (symVol A y g') j := by
    intro g' j
    have hrun : ∀ s' : Fin (Fintype.card J_sym + 1),
        (∑ x : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) s', (B.a_yg y g').width s' x) =
          ∑ q : Fin s'.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier s' q)),
              (B.a_yg y g').w (PrimeSplit.earlier s' q) i := by
      intro s'
      unfold RunIndex Allocation.width
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (Finset.mul_sum univ
        (fun i => (B.a_yg y g').w (PrimeSplit.earlier s' q) i) (Module.finrank ℚ E : ℝ)).symm
    have hsucc := (B.a_yg y g').fit j.succ Module.finrank_pos (symVol_zero A y g')
    have hcast := (B.a_yg y g').fit j.castSucc Module.finrank_pos (symVol_zero A y g')
    rw [hrun j.succ] at hsucc
    rw [hrun j.castSucc] at hcast
    have hsplit :
        (∑ q : Fin j.succ.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier j.succ q)),
              (B.a_yg y g').w (PrimeSplit.earlier j.succ q) i) =
          (∑ q : Fin j.castSucc.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier j.castSucc q)),
              (B.a_yg y g').w (PrimeSplit.earlier j.castSucc q) i) +
          (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i := by
      change (∑ q : Fin (j.val + 1), _) = (∑ q : Fin j.val, _) + _
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) ?_
      · have heq : PrimeSplit.earlier j.succ q.castSucc = PrimeSplit.earlier j.castSucc q :=
          Fin.ext rfl
        rw [heq]
      · have heq : PrimeSplit.earlier j.succ (Fin.last j.val) = j :=
          Fin.ext (by simp [PrimeSplit.earlier])
        rw [heq]
    unfold PrimeSplit.increment
    linarith only [hsucc, hcast, hsplit]
  have htel : ∀ {N_t : ℕ} (f : Fin (N_t + 1) → ℝ) (s' : Fin (N_t + 1)),
      (∑ j : Fin N_t, if s'.val ≤ j.val then f j.succ - f j.castSucc else 0) =
        f (Fin.last N_t) - f s' := by
    intro N_t
    induction N_t with
    | zero =>
      intro f s'
      have hs0 : s' = 0 := Fin.ext (by omega)
      subst hs0; simp
    | succ N_t ih =>
      intro f s'
      rw [Fin.sum_univ_castSucc]
      by_cases hsl : s'.val = N_t + 1
      · have hs : s' = Fin.last (N_t + 1) := Fin.ext (by simpa using hsl)
        subst hs
        have h1 : ∀ j : Fin N_t, ¬ (Fin.last (N_t + 1)).val ≤ j.castSucc.val := fun j => by
          simp only [Fin.val_last, Fin.val_castSucc]; omega
        have h2 : ¬ (Fin.last (N_t + 1)).val ≤ (Fin.last N_t).val := by
          simp only [Fin.val_last]; omega
        rw [Finset.sum_eq_zero fun j _ => by simp only [h1 j, ↓reduceIte]]
        simp only [h2, ↓reduceIte]; ring
      · have hs_lt : s'.val < N_t + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s'.isLt) hsl
        let s'' : Fin (N_t + 1) := ⟨s'.val, hs_lt⟩
        have hs_eq : s' = s''.castSucc := Fin.ext rfl
        have hs_last : s'.val ≤ (Fin.last N_t).val := Nat.le_of_lt_succ hs_lt
        have ih' := ih (fun t => f t.castSucc) s''
        have hsum_eq : (∑ j : Fin N_t, if s'.val ≤ j.castSucc.val then
            f j.castSucc.succ - f j.castSucc.castSucc else 0) =
            ∑ j : Fin N_t, if s''.val ≤ j.val then
              f j.succ.castSucc - f j.castSucc.castSucc else 0 :=
          Finset.sum_congr rfl fun j _ => rfl
        rw [hsum_eq, ih']
        simp only [hs_last, ↓reduceIte]
        have hfl : (Fin.last N_t).succ = Fin.last (N_t + 1) := Fin.ext rfl
        rw [hfl, show f s''.castSucc = f s' from congrArg f hs_eq.symm]
        ring
  rw [hcard_gal, B.log_abs_jointFactor y s, B.log_abs_step1Prod y s, mul_add, Finset.mul_sum]
  have hstep1 :
      (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
        if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
          Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) ≤
      ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
        (ordinary B.p s - symVol A y g' s)) := by
    refine Finset.sum_le_sum fun g' _ => ?_
    rw [Finset.mul_sum]
    calc (∑ j : Fin (Fintype.card J_sym), (Module.finrank ℚ E : ℝ) *
          if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
            Real.log (((B.a_yg y g').p j i).val : ℝ) else 0)
        = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j),
              Real.log (((B.a_yg y g').p j i).val : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ ≤ ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => ((B.a_yg y g').valid j i).2.2.2.1) hd_pos.le
          · exact le_rfl
      _ = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            PrimeSplit.increment (ordinary B.p) (symVol A y g') j else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs; exact halloc_w g' j; rfl
      _ = (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
            (ordinary B.p s - symVol A y g' s) := by
          simpa only [PrimeSplit.increment] using
            htel (fun t => ordinary B.p t - symVol A y g' t) s
  have hstep2 : (Module.finrank ℚ E : ℝ) * ordinary B.p s =
      ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_gal]
  calc (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
          if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
            Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) +
        (Module.finrank ℚ E : ℝ) * ordinary B.p s
      ≤ (∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
            (ordinary B.p s - symVol A y g' s))) + ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
        linarith only [hstep1, hstep2]
    _ = ∑ g' : Gal(E/ℚ),
          ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) + symVol A y g' s) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact identity `∑ g', symVol A y g' ((equiv i_sym).succ) = (packet hζ 1 t ((D_leaf i_sym).V y)).B`. -/
theorem sum_symVol_succ_eq_packetB
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf) (i_sym : J_sym) (y : Parts X Z) :
    (∑ g' : Gal(E/ℚ), symVol A y g' ((Fintype.equivFin J_sym i_sym).succ)) =
      (Erdos137.Price.packet hζ 1 t_mesh ((D_leaf i_sym).V y)).B := by
  have hact := A.m.active_log hζ ((D_leaf i_sym).V y) (A.bits i_sym y) ((D_leaf i_sym).bit y)
    (1 : ℝ) zero_lt_one
  rw [← hact]
  refine Finset.sum_congr rfl fun g' _ => ?_
  unfold symVol Placement.volume symPatterns meshPattern
  dsimp only
  have hset : symActive A y g' ((Fintype.equivFin J_sym i_sym).succ) =
      A.m.active ((D_leaf i_sym).V y) g' := by
    rw [symActive_succ, Equiv.symm_apply_apply]
  rw [Finset.sum_coe_sort (symActive A y g' ((Fintype.equivFin J_sym i_sym).succ))
    (fun u => (A.m.band u).len), hset]
  exact Finset.sum_congr rfl fun u _ => (Band.len_scale (A.m.band u) 1 zero_lt_one).symm

/-- `Real.log |B.coordProd a_sel q_live y| ≤ (sheetOldVol B p_sel w.1 y + packet.B) / |Gal(E/ℚ)|`
for any `Filled p_sel.val a_base` history updated at `p_sel` and live Piece 1 coordinate `i_sym`. -/
theorem log_abs_coordProd_le_sheetOldVol
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z) :
    let a_sel := Function.update a_base p_sel (some i_sel)
    let v_sym : Fin (r₄Card J_sym n_coord) :=
      (((B.e_rk.symm (.inl (.inl i_sym))).castAdd (rkCard J_sym n_coord)).castAdd
        (r₂Card J_sym n_coord))
    let q := plainWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀ (w, v_sym)
    Real.log |(B.coordProd a_sel q y : ℝ)| ≤
      (sheetOldVol B p_sel w.1 y + (Erdos137.Price.packet hζ 1 t_mesh ((D_leaf i_sym).V y)).B) /
        (Fintype.card (Gal(E/ℚ)) : ℝ) := by
  intro a_sel v_sym q
  have hgal_pos : (0 : ℝ) < Fintype.card (Gal(E/ℚ)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀' hgal_pos]
  have hlog : Real.log |(B.coordProd a_sel q y : ℝ)| =
      ∑ r : Fin G, match a_sel r with
        | none => 0
        | some _ => Real.log |(B.jointFactor y (symOf B.e_rk (q r)) : ℝ)| := by
    unfold GridAllocBase.coordProd
    push_cast
    rw [abs_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun r _ => by cases a_sel r <;> simp
    · intro r _
      rw [abs_ne_zero]
      cases a_sel r with
      | none => simp
      | some _ =>
        exact_mod_cast Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.jointFactor_natAbs_pos y _))
  rw [hlog, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
  have hp_at : a_sel p_sel = some i_sel := Function.update_self ..
  have hq_at : q p_sel = v_sym := plain_at (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀ w v_sym
  have hsym_at : symOf B.e_rk v_sym = (Fintype.equivFin J_sym i_sym).succ :=
    (symOf_eq_succ_iff B.e_rk v_sym (Fintype.equivFin J_sym i_sym)).mpr
      ⟨B.e_rk.symm (.inl (.inl i_sym)), rfl, by simp⟩
  have hterm_p :
      (Fintype.card (Gal(E/ℚ)) : ℝ) *
        (match a_sel p_sel with
          | none => 0
          | some _ => Real.log |(B.jointFactor y (symOf B.e_rk (q p_sel)) : ℝ)|) ≤
      (∑ g' : Gal(E/ℚ),
        (ordinary B.p (Fin.last (Fintype.card J_sym)) -
          symVol A y g' (Fin.last (Fintype.card J_sym)))) +
      (Erdos137.Price.packet hζ 1 t_mesh ((D_leaf i_sym).V y)).B := by
    rw [hp_at, hq_at, hsym_at]
    refine (log_abs_jointFactor_le_sum_gal B y ((Fintype.equivFin J_sym i_sym).succ)).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_symVol_succ_eq_packetB A i_sym y]
  have hterm_off :
      (∑ r ∈ (Finset.univ : Finset (Fin G)).erase p_sel,
        (Fintype.card (Gal(E/ℚ)) : ℝ) *
          (match a_sel r with
            | none => 0
            | some _ => Real.log |(B.jointFactor y (symOf B.e_rk (q r)) : ℝ)|)) ≤
      ∑ r : Fin G,
        if r < p_sel then
          ∑ g' : Gal(E/ℚ),
            ((ordinary B.p (Fin.last (Fintype.card J_sym)) -
              symVol A y g' (Fin.last (Fintype.card J_sym))) +
              symVol A y g' (symOf B.e_rk (w.1 r)))
        else 0 := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin G))
      (fun r : Fin G => if r < p_sel then
        ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
          symVol A y g' (symOf B.e_rk (w.1 r))) else 0) (Finset.mem_univ p_sel)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_ne : r ≠ p_sel := (Finset.mem_erase.mp hr).1
    have ha_off : a_sel r = a_base r := Function.update_of_ne hr_ne ..
    have hq_off : q r = w.1 r :=
      plain_off (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀ w v_sym r hr_ne
    rw [ha_off, hq_off]
    by_cases hlt : r < p_sel
    · simp only [hlt, ↓reduceIte]
      have hne_none : a_base r ≠ none := fun hnone => Nat.not_lt.mpr ((hf r).mp hnone) hlt
      obtain ⟨z_r, hz_r⟩ := Option.ne_none_iff_exists.mp hne_none
      rw [← hz_r]
      exact log_abs_jointFactor_le_sum_gal B y (symOf B.e_rk (w.1 r))
    · simp only [hlt, ↓reduceIte]
      have hge : p_sel.val ≤ r.val := Nat.le_of_not_lt (fun h => hlt h)
      have hnone : a_base r = none := (hf r).mpr hge
      rw [hnone, mul_zero]
  unfold sheetOldVol
  linarith only [hterm_p, hterm_off]

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.log_abs_jointFactor_le_sum_gal
#print axioms Erdos137.FinalSheetAssembly.sum_symVol_succ_eq_packetB
#print axioms Erdos137.FinalSheetAssembly.log_abs_coordProd_le_sheetOldVol
