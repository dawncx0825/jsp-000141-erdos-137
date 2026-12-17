import UpFinalJointTape

set_option autoImplicit false

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Erdos137.Relative.Joint.allProfiles
attribute [local instance] Erdos137.Calibration.pageFintype

private theorem joint_bose : Bose := by
  have := Cone.costs
  exact bose

private theorem joint_segre : Degree.SegreTheory := by
  have := Cone.costs
  exact Degree.segreTheory

attribute [local instance] joint_bose joint_segre



/-! ## Section 3b: Single-Coordinate Emission & General Sub-Slice Infrastructure -/

section SubSliceInfra

private theorem band_scale_scale' (B_band : Band) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (B_band.scale a ha).scale b hb = B_band.scale (b * a) (mul_pos hb ha) := by
  ext <;> simp [Band.scale, mul_assoc]

theorem coordMarker_emits {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord G m₁ n_kit D_alloc d₀ d_kit : ℕ}
    [NeZero M] [Nonempty (Parts X Z)] [NeZero n_kit] [NeZero (r₄Card J_sym n_coord)]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B)
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z n_kit d_kit C_kit ε_kit)
    (hz_eq : Z + 1 = 2 ^ d₀)
    {e_c H_f : ℝ}
    (hN : Narrow (etaCirc G) (maxDepth (Bool × Cell X) Z d₀))
    (hηe : etaCirc G ≤ e_c) (he_lt : e_c < 1)
    (F_single : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c
      (fun _ => H_f) portion (fun l _ => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN l)
      0 Finset.univ (partsJ X Z d₀ (etaCirc G) hz_eq hN))
    (top : ℝ) (h_top_Hf : top ≤ H_f)
    (h_top_em : levelTop top (partsDepthBound X Z) ≤ B.t_top)
    (h_pad : (Calendar.pad G).z ≤ (1 - e_c) ^ partsDepthBound X Z)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {s_v : FinPlace E} (hv_p : s_v.resPrime = B.p none)
    (a : History G (Fin m₁)) (j : Fin G → Fin (r₄Card J_sym n_coord))
    {κ : ℝ} (L : ScaledModel s_v κ) (V_w : World L.series)
    (x_j : V_w.Val (fun _ =>
      (detTapeFleet (p := pairProj (Parts X Z) n_kit)
        (coordTape (multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN)
          B.t_top a₀ b₀) P.jointPasses a j) F_single (fun _ _ _ => rfl)).work.Y))
    (hz_j : V_w.Sees
      ((coordMarkerTest (p := pairProj (Parts X Z) n_kit)
        (coordTape (multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN)
          B.t_top a₀ b₀) P.jointPasses a j) F_single (fun _ _ _ => rfl)).read L) x_j)
    (u : Fin n_kit) (t : ℝ) (ht : t ∈ Set.Icc 0 top)
    (q : β_fill G (Fin m₁) (fillerCount A B.a_yg))
    (r_sl : α_fill E A.m)
    (hr_sl : r_sl ∈ (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu).R.slots q)
    (hpos : 0 < ((markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu).ledger a).q
      q r_sl (j ((markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu).R.pos q))) :
    let Cf := markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu
    let T_j := coordTape (multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN)
      B.t_top a₀ b₀) P.jointPasses a j
    Cold.Emits L V_w (Cf.R.τ q r_sl) (partsJ X Z d₀ (etaCirc G) hz_eq hN)
      (Cold.physical s_v.resPrime (Cf.R.shift q) (Cf.R.D q r_sl))
      ((Cf.ledger a).q q r_sl (j (Cf.R.pos q))) t
      (fun t_w w => (detTapeFleet (p := pairProj (Parts X Z) n_kit) T_j F_single (fun _ _ _ => rfl)).out PUnit.unit (x_j t_w w) u) := by
  intro Cf T_j
  let init₀ := multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN) B.t_top a₀ b₀
  have hw_pos : ∀ y : Parts X Z, 0 < portion y := portion_pos
  have h_ec_pos : 0 ≤ 1 - e_c := sub_nonneg.mpr he_lt.le
  have hh_em : ∀ (y : Parts X Z) (d' : ℕ), portion y = 1 / (2 : ℝ) ^ d' →
      (Calendar.pad G).z ≤ (1 - e_c) ^ d' ∧ levelTop t d' ≤ B.t_top := by
    intro y d' hpow
    have hd_le : d' ≤ partsDepthBound X Z := portion_depth_le_partsDepthBound y hpow
    refine ⟨h_pad.trans (pow_le_pow_of_le_one h_ec_pos (by linarith only [hηe, etaCirc_pos G]) hd_le), ?_⟩
    have hlt1 : levelTop t d' ≤ levelTop top d' :=
      mul_le_mul_of_nonneg_left ht.2 (pow_nonneg (by norm_num) d')
    have hlt2 : levelTop top d' ≤ levelTop top (partsDepthBound X Z) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd_le) (ht.1.trans ht.2)
    exact (hlt1.trans hlt2).trans h_top_em
  have ht_Hf : t ≤ H_f := ht.2.trans h_top_Hf
  have ht_top_eq : levelTop t 0 = t := by simp [levelTop]
  rcases q with ⟨r_row, z_cand⟩ | ⟨r_row, idx⟩
  · have hr_in : r_sl ∈ Finset.univ.image Sum.inl := by simpa [Cf, markedFill] using hr_sl
    rcases Finset.mem_image.mp hr_in with ⟨⟨g_aut, x_band⟩, _, rfl⟩
    have ha_eq : a r_row = some z_cand := by
      cases ha_r : a r_row with
      | none =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
        rw [ha_r] at hpos; simp at hpos
      | some z' =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
        rw [ha_r] at hpos
        dsimp only [Option.elim_some, Cf, markedFill] at hpos
        split_ifs at hpos with hz'
        · subst hz'; rfl
        · omega
    have hask_pos : 0 < asks A B.e_rk (g_aut, x_band) (j r_row) := by
      change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
      rw [ha_eq] at hpos; simpa [Cf, markedFill] using hpos
    have hsym_ne : symOf B.e_rk (j r_row) ≠ 0 :=
      fun hz0 => hask_pos.ne' (symOf_asks_zero A B.e_rk hz0 (g_aut, x_band))
    have hsym_pos : 0 < (symOf B.e_rk (j r_row)).val :=
      Nat.pos_of_ne_zero (fun h0 => hsym_ne (Fin.ext h0))
    let j_s : Fin (Fintype.card J_sym) := ⟨(symOf B.e_rk (j r_row)).val - 1, by
      have := (symOf B.e_rk (j r_row)).isLt; omega⟩
    have hsym_succ : symOf B.e_rk (j r_row) = j_s.succ := Fin.ext (by
      change (symOf B.e_rk (j r_row)).val = ((symOf B.e_rk (j r_row)).val - 1) + 1; omega)
    have hq_count : (Cf.ledger a).q (.inl (r_row, z_cand)) (.inl (g_aut, x_band)) (j r_row) =
        countAt (fun y : Parts X Z => x_band ∈ symActive A y g_aut j_s.succ) Finset.univ := by
      change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) = _
      rw [ha_eq]; simp only [Option.elim_some, Cf, markedFill, ↓reduceIte]
      exact asks_eq_countAt A B.e_rk hsym_succ g_aut x_band
    have hband_eq : (A.m.band x_band).scale
        (Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r_row, z_cand)))) (Real.exp_pos _) =
        Cold.physical s_v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
          (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))) := by
      change _ = ((A.m.band x_band).scale (P.J₀.band (r_row, z_cand)).lo (P.J₀.band (r_row, z_cand)).pos).scale
        ((s_v.resPrime.val : ℝ) ^ P.J₀.shift (r_row, z_cand))
        (pow_pos (by exact_mod_cast s_v.resPrime.property.pos) _)
      rw [band_scale_scale']; congr 1; rw [hv_p, P.hJ_pos (r_row, z_cand)]
    have hem := detTapeFleet_emission_padded T_j F_single (fun _ _ _ => rfl) hz_j u g_aut
      (fun y : Parts X Z => x_band ∈ symActive A y g_aut j_s.succ) G
      (A.m.band x_band) (Real.exp_pos (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r_row, z_cand))))
      he_lt hw_pos
      (fun y hy _i_k => P.jointPasses_includes_active init₀ a j ha_eq hsym_succ y _i_k g_aut hy)
      ht_Hf hh_em
      (D := Cold.physical s_v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
        (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))))
      (by rw [← hband_eq]; exact tight_root e_c _)
    rw [ht_top_eq] at hem
    change Cold.Emits L V_w g_aut⁻¹ (partsJ X Z d₀ (etaCirc G) hz_eq hN)
      (Cold.physical s_v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
        (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))))
      ((Cf.ledger a).q (.inl (r_row, z_cand)) (.inl (g_aut, x_band)) (j r_row)) t _
    rw [hq_count]; exact hem
  · have hr_in : r_sl ∈ ({Sum.inr PUnit.unit} : Finset (α_fill E A.m)) := by simpa [Cf, markedFill] using hr_sl
    rw [Finset.mem_singleton] at hr_in; subst hr_in
    obtain ⟨z', ha_eq⟩ : ∃ z', a r_row = some z' := by
      cases ha_r : a r_row with
      | none =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inr (r_row, idx)))) (.inr PUnit.unit) (j r_row) > 0 at hpos
        rw [ha_r] at hpos; simp at hpos
      | some z' => exact ⟨z', rfl⟩
    let y₀ : Parts X Z := ((eFiller A B.a_yg).symm idx).2.1
    let g₀ : Gal(E/ℚ) := ((eFiller A B.a_yg).symm idx).2.2.1
    have hq_count : (Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row) =
        countAt (fun y : Parts X Z => y = y₀) Finset.univ := by
      have h1 : (Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row) = 1 := by
        change (Option.elim (a r_row) 0 (Cf.ask (.inr (r_row, idx)))) (.inr PUnit.unit) (j r_row) = 1
        rw [ha_eq]; rfl
      have h2 : countAt (fun y : Parts X Z => y = y₀) Finset.univ = 1 := by
        rw [countAt, Finset.card_eq_one]; exact ⟨y₀, by ext y; simp⟩
      exact h1.trans h2.symm
    have hband_eq : (P.bandFill (r_row, idx)).scale
        (((B.p none).val : ℝ) ^ P.shiftFill (r_row, idx))
        (pow_pos (by exact_mod_cast (B.p none).property.pos) _) =
        Cold.physical s_v.resPrime (Cf.R.shift (.inr (r_row, idx)))
          (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)) := by
      change (P.bandFill (r_row, idx)).scale (((B.p none).val : ℝ) ^ P.shiftFill (r_row, idx)) _ =
        (P.bandFill (r_row, idx)).scale ((s_v.resPrime.val : ℝ) ^ P.shiftFill (r_row, idx)) _
      congr 1; rw [hv_p]
    have hem := detTapeFleet_emission_padded T_j F_single (fun _ _ _ => rfl) hz_j u g₀
      (fun y : Parts X Z => y = y₀) G (P.bandFill (r_row, idx))
      (pow_pos (show (0 : ℝ) < ((B.p none).val : ℝ) by exact_mod_cast (B.p none).property.pos) (P.shiftFill (r_row, idx)))
      he_lt hw_pos
      (fun y hy i_k => by subst hy; exact P.jointPasses_includes_filler init₀ a j ha_eq idx i_k)
      ht_Hf hh_em
      (D := Cold.physical s_v.resPrime (Cf.R.shift (.inr (r_row, idx)))
        (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)))
      (by rw [← hband_eq]; exact tight_root e_c _)
    rw [ht_top_eq] at hem
    change Cold.Emits L V_w g₀⁻¹ (partsJ X Z d₀ (etaCirc G) hz_eq hN)
      (Cold.physical s_v.resPrime (Cf.R.shift (.inr (r_row, idx)))
        (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)))
      ((Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row)) t _
    rw [hq_count]; exact hem

theorem coordModTest_taps {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {s_v : FinPlace K} {κ : ℝ} (L : ScaledModel s_v κ) (V_w : World L.series)
    (x_j : V_w.Val (fun _ => (detTapeFleet u F hs).work.Y))
    {top : ℝ} {m_val : ℕ}
    (hsees : V_w.Sees ((coordModTest u F hs top m_val).read L) x_j)
    (i : Fin b) :
    V_w.HasTapMod (Cut.full J) top m_val
      (fun t_w w => (detTapeFleet u F hs).out PUnit.unit (x_j t_w w) i) := by
  simp only [coordModTest, Test.read_sum, World.sees_finset_sup, Test.read_tap, Tap.sees_read] at hsees
  exact (hsees.2 i (Finset.mem_univ i)).2

/-- Sub-slice word width: `n_sub` at site `p` and `r₄` everywhere else. -/
def subWidth (r₄ : ℕ) {G : ℕ} (p : Fin G) (n_sub : ℕ) (q : Fin G) : ℕ :=
  if q = p then n_sub else r₄

theorem subWidth_here (r₄ : ℕ) {G : ℕ} (p : Fin G) (n_sub : ℕ) :
    subWidth r₄ p n_sub p = n_sub := if_pos rfl

theorem subWidth_off (r₄ : ℕ) {G : ℕ} (p : Fin G) (n_sub : ℕ) (q : Fin G) (hq : q ≠ p) :
    subWidth r₄ p n_sub q = r₄ := if_neg hq

theorem subWidth_le {r₄ n_sub G : ℕ} (p : Fin G) (h : n_sub ≤ r₄) (q : Fin G) :
    subWidth r₄ p n_sub q ≤ r₄ := by
  unfold subWidth; split_ifs; exact h; exact le_rfl

instance subWidth_nonempty (r₄ : ℕ) {G : ℕ} (p : Fin G) (n_sub : ℕ)
    [NeZero r₄] [NeZero n_sub] (q : Fin G) : Nonempty (Fin (subWidth r₄ p n_sub q)) :=
  ⟨⟨0, by unfold subWidth; split_ifs; exact NeZero.pos n_sub; exact NeZero.pos r₄⟩⟩

/-- Lift one letter of `subWidth r₄ p n_sub` into `Fin r₄` via `θ` at `p`. -/
def subLiftAt {G r₄ n_sub : ℕ} (p : Fin G) (θ : Fin n_sub → Fin r₄)
    (q : Fin G) (j : Fin (subWidth r₄ p n_sub q)) : Fin r₄ :=
  if h : q = p then θ (j.cast (by rw [h, subWidth_here]))
  else j.cast (subWidth_off r₄ p n_sub q h)

/-- Lift a full sub-slice word into `Fin G → Fin r₄`. -/
def subLift {G r₄ n_sub : ℕ} (p : Fin G) (θ : Fin n_sub → Fin r₄)
    (w : Word (subWidth r₄ p n_sub)) : Fin G → Fin r₄ :=
  fun q => subLiftAt p θ q (w q)

/-- Order-preserving lane equivalence `OtherWords p u₀ × Fin n_sub ≃ Word (subWidth r₄ p n_sub)`. -/
def subLanes {G r₄ n_sub : ℕ} (p : Fin G) (u₀ : Fin r₄) :
    OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin n_sub ≃ Word (subWidth r₄ p n_sub) where
  toFun a q :=
    if h : q = p then a.2.cast (by rw [h, subWidth_here])
    else (a.1.1 q).cast (subWidth_off r₄ p n_sub q h).symm
  invFun w :=
    (⟨fun q => if h : q = p then u₀ else (w q).cast (subWidth_off r₄ p n_sub q h), by simp⟩,
      (w p).cast (subWidth_here r₄ p n_sub))
  left_inv := by
    rintro ⟨g, i⟩
    refine Prod.ext (Subtype.ext (funext fun q => ?_)) ?_
    · by_cases h : q = p
      · subst q; simp [g.2]
      · simp [h]
    · simp
  right_inv w := funext fun q => by
    by_cases h : q = p
    · subst q; simp
    · simp [h]

theorem subLift_subLanes {G r₄ n_sub : ℕ} (p : Fin G) (u₀ : Fin r₄)
    (θ : Fin n_sub → Fin r₄) (g : OtherWords (m := fun _ : Fin G => r₄) p u₀) (i : Fin n_sub) :
    subLift p θ (subLanes p u₀ (g, i)) = plainWords (m := fun _ : Fin G => r₄) p u₀ (g, θ i) := by
  funext q
  by_cases h : q = p
  · subst q
    simp only [subLift, subLiftAt, subLanes, Equiv.coe_fn_mk, ↓reduceDIte, Fin.cast_eq_self]
    rw [plain_at]
    exact congrArg θ (Fin.ext rfl)
  · simp [subLift, subLiftAt, subLanes, h, plain_off (m := fun _ : Fin G => r₄) p u₀ g (θ i) q h]

def subLedger {K α β σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) (θ : Fin n_sub → Fin r₄) (C : Menu K α β σ G r₄) (a : History G σ) :
    Ledger K (Fin G) α β (subWidth r₄ p n_sub) :=
  { C.R with q := fun u s j => (C.ledger a).q u s (subLiftAt p θ (C.R.pos u) j) }

def subScales {K α β σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) (θ : Fin n_sub → Fin r₄) (C : Menu K α β σ G r₄) (a : History G σ)
    (τ : K →+* ℂ) (q : Fin G) (j : Fin (subWidth r₄ p n_sub q)) : ℝ :=
  C.scale a τ q (subLiftAt p θ q j)

def subFactors {K σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) (x : State K σ G r₄) (q : Fin G) : Factor K (subWidth r₄ p n_sub q) :=
  if h : q = p then 1
  else (x.mat q).submatrix (Fin.cast (subWidth_off r₄ p n_sub q h))
    (Fin.cast (subWidth_off r₄ p n_sub q h))

def subStep {G r₄ n_sub : ℕ} (p : Fin G) (step : Fin G → Fin r₄ → ℝ)
    (q : Fin G) (j : Fin (subWidth r₄ p n_sub q)) : ℝ :=
  if h : q = p then 0 else step q (j.cast (subWidth_off r₄ p n_sub q h))

theorem subDepth_subLanes {G r₄ n_sub : ℕ} (p : Fin G) (u₀ : Fin r₄)
    (step : Fin G → Fin r₄ → ℝ) (D : ℝ)
    (g : OtherWords (m := fun _ : Fin G => r₄) p u₀) (i : Fin n_sub) :
    Varying.depth D (subStep p step) (subLanes p u₀ (g, i)) =
      laneBase (m := fun _ : Fin G => r₄) p u₀ D step g := by
  unfold Varying.depth laneBase
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hp0 : subStep p step p (subLanes p u₀ (g, i) p) = 0 := dif_pos rfl
  rw [hp0, zero_add]
  refine congrArg (D + ·) (Finset.sum_congr rfl fun q hq => ?_)
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  simp [subStep, subLanes, hne]

theorem subFactors_unit {K σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) {x : State K σ G r₄} {B H : ℝ} (hx : Valid B H p.val x) (q : Fin G) :
    IsUnit (subFactors (n_sub := n_sub) p x q) := by
  unfold subFactors
  split_ifs with h
  · exact isUnit_one
  · exact (Matrix.isUnit_submatrix_equiv (finCongr (subWidth_off r₄ p n_sub q h))
      (finCongr (subWidth_off r₄ p n_sub q h))).mpr (hx.test q).unit

theorem subFactors_small {K σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) {x : State K σ G r₄} {B H : ℝ} (hx : Valid B H p.val x) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (q : Fin G) (i : Fin (subWidth r₄ p n_sub q)) (τ : K →ₐ[ℚ] ℂ)
    (j : Fin (subWidth r₄ p n_sub q)) :
    ‖τ (subFactors (n_sub := n_sub) p x q i j : K)‖ ≤ B := by
  unfold subFactors
  split_ifs with h
  · exact (legal_one (K := K) (n := subWidth r₄ p n_sub q) hB hH).small i τ j
  · exact (hx.test q).small _ τ _

/-- Coordinate linear form on a product space `∀ w, Y w`. -/
def subForm {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    (Y : ι → Type) (out : ∀ w, Y w → 𝓞 K) :
    (ι → 𝓞 K) →ₗ[𝓞 K] ((∀ w, Y w) → 𝓞 K) :=
  Trial.lin fun w y => out w (y w)

theorem datum_subForm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : ℕ} {m : Fin G → ℕ}
    (Y : Word m → Type) (out : ∀ w, Y w → 𝓞 K) (w : Word m) :
    datum (m := m) (subForm Y out) w = fun y => out w (y w) := by
  funext y
  simp only [datum, subForm, Trial.lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single w]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  simp

theorem wordForm_subForm_subLanes {K σ : Type} [Field K] [NumberField K] {G r₄ n_sub : ℕ}
    (p : Fin G) (u₀ : Fin r₄) (x : State K σ G r₄)
    (Y : Word (subWidth r₄ p n_sub) → Type) (out : ∀ w, Y w → 𝓞 K)
    (g : OtherWords (m := fun _ : Fin G => r₄) p u₀) (i : Fin n_sub)
    (y : ∀ w, Y w) :
    wordForm (subFactors (n_sub := n_sub) p x) (subForm Y out) (subLanes p u₀ (g, i)) y =
      ∑ g' : OtherWords (m := fun _ : Fin G => r₄) p u₀,
        (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p, x.mat r (g.1 r) (g'.1 r)) *
          out (subLanes p u₀ (g', i)) (y (subLanes p u₀ (g', i))) := by
  change ∑ w : Word (subWidth r₄ p n_sub),
    (∏ r : Fin G, subFactors p x r (subLanes p u₀ (g, i) r) (w r)) * out w (y w) = _
  rw [← (subLanes p u₀ (n_sub := n_sub)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [Finset.sum_eq_single i]
  · congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    have hp1 : subFactors (n_sub := n_sub) p x p (subLanes p u₀ (g, i) p) (subLanes p u₀ (g', i) p) = 1 := by
      simp [subFactors, subLanes, Matrix.one_apply]
    rw [hp1, one_mul]
    exact Finset.prod_congr rfl fun r hr => by
      have hne : r ≠ p := (Finset.mem_erase.mp hr).1
      simp [subFactors, subLanes, hne]
  · intro i' _ hi'
    have hp0 : subFactors (n_sub := n_sub) p x p (subLanes p u₀ (g, i) p) (subLanes p u₀ (g', i') p) = 0 := by
      have hne : i.val ≠ i'.val := fun h => hi' (Fin.ext h.symm)
      simp [subFactors, subLanes, Fin.ext_iff, hne]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) hp0, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem mat_transport {R X : Type}
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → (Fin n → X) → Fin n → ℝ)
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R)
    (s₁ : Fin n₁ → X) (s₂ : Fin n₂ → X)
    (hA : ∀ a b, A₁ a b = A₂ (a.cast h) (b.cast h)) (hs : ∀ a, s₁ a = s₂ (a.cast h)) (j : Fin n₁) :
    F n₁ A₁ s₁ j = F n₂ A₂ s₂ (j.cast h) := by
  subst h
  have e1 : A₁ = A₂ := Matrix.ext fun a b => hA a b
  have e2 : s₁ = s₂ := funext fun a => hs a
  subst e1; subst e2; rfl

private theorem pos_transport {P R X : Type} {m₁ m₂ : P → ℕ}
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → (Fin n → X) → Fin n → ℝ)
    (M₁ : ∀ q, Matrix (Fin (m₁ q)) (Fin (m₁ q)) R) (M₂ : ∀ q, Matrix (Fin (m₂ q)) (Fin (m₂ q)) R)
    (q p₁ p₂ : P) (h₁ : p₁ = q) (h₂ : p₂ = q) (hq : m₁ q = m₂ q)
    (hM : ∀ a b, M₁ q a b = M₂ q (a.cast hq) (b.cast hq))
    (s₁ : Fin (m₁ p₁) → X) (s₂ : Fin (m₂ p₂) → X)
    (hs : ∀ a : Fin (m₁ q), s₁ (a.cast (congrArg m₁ h₁.symm)) =
      s₂ (a.cast (hq.trans (congrArg m₂ h₂.symm))))
    (j : Fin (m₁ q)) :
    F (m₁ p₁) (M₁ p₁) s₁ (j.cast (congrArg m₁ h₁.symm)) =
      F (m₂ p₂) (M₂ p₂) s₂ ((j.cast hq).cast (congrArg m₂ h₂.symm)) := by
  subst h₁; subst h₂
  exact mat_transport F hq (M₁ _) (M₂ _) s₁ s₂ hM hs j

theorem localRate_congr_width {K α β P : Type} [Field K] [NumberField K]
    [Fintype P] [DecidableEq P] {m₁ m₂ : P → ℕ}
    (M₁ : ∀ q, Matrix (Fin (m₁ q)) (Fin (m₁ q)) (𝓞 K))
    (M₂ : ∀ q, Matrix (Fin (m₂ q)) (Fin (m₂ q)) (𝓞 K))
    (R₁ : Ledger K P α β m₁) (R₂ : Ledger K P α β m₂)
    (S₁ : (K →+* ℂ) → ∀ q, Fin (m₁ q) → ℝ)
    (S₂ : (K →+* ℂ) → ∀ q, Fin (m₂ q) → ℝ)
    (N : ℕ) (q : P) (hq : m₁ q = m₂ q)
    (hM : ∀ (a b : Fin (m₁ q)), M₁ q a b = M₂ q (a.cast hq) (b.cast hq))
    (hS : ∀ τ (a : Fin (m₁ q)), S₁ τ q a = S₂ τ q (a.cast hq))
    (hU : R₁.U = R₂.U) (hpos : R₁.pos = R₂.pos)
    (hslots : ∀ u, R₁.slots u = R₂.slots u) (hD : ∀ u s, R₁.D u s = R₂.D u s)
    (hq_eq : ∀ u (hu : R₁.pos u = q) s (a : Fin (m₁ q)),
      R₁.q u s (a.cast (congrArg m₁ hu.symm)) = R₂.q u s (a.cast (hq.trans (congrArg m₂ (hpos ▸ hu).symm))))
    (j : Fin (m₁ q)) :
    localRate M₁ R₁ N S₁ q j = localRate M₂ R₂ N S₂ q (j.cast hq) := by
  have hg : ∀ τ : K →+* ℂ, gamma M₁ S₁ τ q j = gamma M₂ S₂ τ q (j.cast hq) := fun τ =>
    mat_transport
      (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) (𝓞 K)) (sv : Fin n → (K →+* ℂ) → ℝ) (jj : Fin n) =>
        gamma (P := PUnit.{1}) (m := fun _ => n) (fun _ => A) (fun σ _ a => sv a σ) τ PUnit.unit jj)
      hq (M₁ q) (M₂ q) (fun a σ => S₁ σ q a) (fun a σ => S₂ σ q a) hM
      (fun a => funext fun σ => hS σ a) j
  have hj : localJet M₁ R₁ N q j = localJet M₂ R₂ N q (j.cast hq) := by
    unfold localJet
    rw [hU]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hpu : R₂.pos u = q
    · have hpu1 : R₁.pos u = q := (congrFun hpos u).trans hpu
      rw [dif_pos hpu1, dif_pos hpu, hslots]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hD]
      exact congrArg (· * (R₂.D u s).len) (pos_transport
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) (𝓞 K)) (sq : Fin n → ℕ) (jj : Fin n) =>
          pivotSum A (selectors K sq) N jj)
        M₁ M₂ q (R₁.pos u) (R₂.pos u) hpu1 hpu hq hM (R₁.q u s) (R₂.q u s) (hq_eq u hpu1 s) j)
    · have hpu1 : ¬ R₁.pos u = q := by rwa [congrFun hpos u]
      rw [dif_neg hpu1, dif_neg hpu]
  unfold localRate
  simp_rw [hg, hj]

theorem subOriginal_mean {E α β σ : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {G rk n_sub : ℕ} [NeZero rk] [NeZero n_sub]
    (p : Fin G) (u₀ : Fin ((rk + rk) + (rk + rk)))
    (θ : Fin n_sub → Fin ((rk + rk) + (rk + rk)))
    (Cf : Menu E α β σ G ((rk + rk) + (rk + rk)))
    (D₀ : ℝ) (hw : ∀ τ q j, Cf.weight τ q j = discount rk D₀ j)
    (a : History G σ) (m_val : ℕ) :
    haveI : NeZero ((rk + rk) + (rk + rk)) := ⟨by have := NeZero.pos rk; omega⟩
    (𝔼 w : Word (subWidth ((rk + rk) + (rk + rk)) p n_sub),
      original (subLedger p θ Cf a) Cf.r (subScales p θ Cf a) m_val w) =
      Cf.offset p m_val +
        (Module.finrank ℚ E : ℝ) * (𝔼 i : Fin n_sub, discount rk D₀ (θ i)) := by
  let r₄ := (rk + rk) + (rk + rk)
  letI : NeZero r₄ := ⟨by have := NeZero.pos rk; omega⟩
  rw [← Fintype.expect_equiv (subLanes (G := G) (r₄ := r₄) (n_sub := n_sub) p u₀)
    (fun z => original (subLedger p θ Cf a) Cf.r (subScales p θ Cf a) m_val (subLanes p u₀ z))
    _ (fun _ => rfl)]
  have hpt : ∀ z : OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin n_sub,
      original (subLedger p θ Cf a) Cf.r (subScales p θ Cf a) m_val (subLanes p u₀ z) =
        (∑ τ : E →+* ℂ, (Real.log (Cf.r τ) - Real.log (m_val : ℝ))) +
        (∑ q ∈ (Finset.univ : Finset (Fin G)).erase p, ∑ τ : E →+* ℂ, Cf.weight τ q (z.1.1 q)) +
        (Module.finrank ℚ E : ℝ) * discount rk D₀ (θ z.2) := by
    rintro ⟨g, i⟩
    have hcomp : original (subLedger p θ Cf a) Cf.r (subScales p θ Cf a) m_val (subLanes p u₀ (g, i)) =
        original (Cf.ledger a) Cf.r (Cf.scale a) m_val (subLift p θ (subLanes p u₀ (g, i))) := by
      simp only [original, units, subLedger, Calibration.size, subScales, subLift]; rfl
    rw [hcomp, subLift_subLanes, Cf.original_eq a m_val,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p), plain_at]
    have hoff : (∑ q ∈ Finset.univ.erase p, ∑ τ : E →+* ℂ,
          Cf.weight τ q (plainWords (m := fun _ : Fin G => r₄) p u₀ (g, θ i) q)) =
        ∑ q ∈ Finset.univ.erase p, ∑ τ : E →+* ℂ, Cf.weight τ q (g.1 q) :=
      Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun τ _ => by
        rw [plain_off (m := fun _ : Fin G => r₄) p u₀ g (θ i) q (Finset.mem_erase.mp hq).1]
    rw [hoff]
    have hhere : (∑ τ : E →+* ℂ, Cf.weight τ p (θ i)) =
        (Module.finrank ℚ E : ℝ) * discount rk D₀ (θ i) := by
      simp_rw [hw]; simp [Finset.sum_const, Finset.card_univ, Embeddings.card]
    rw [hhere]; ring
  simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hu0 : Cf.weight = fun _ _ j => discount rk D₀ j := funext fun τ => funext fun q => funext fun j => hw τ q j
  let S_er := (Finset.univ : Finset (Fin G)).erase p
  have hmid : (𝔼 z : OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin n_sub,
        ∑ q ∈ S_er, ∑ τ : E →+* ℂ, Cf.weight τ q (z.1.1 q)) =
      ∑ q ∈ S_er, Cf.baseRate q := by
    rw [expect_sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ S_er := hq
    let e_ow : OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin n_sub ≃
        (↥S_er → Fin r₄) × Fin n_sub :=
      Equiv.prodCongr
        { toFun := fun g r => g.1 r.1
          invFun := fun v => ⟨fun r => if hr : r = p then u₀ else v ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩, by simp⟩
          left_inv := fun g => Subtype.ext (funext fun r => by
        by_cases hr : r = p
        · subst hr; simp [g.2]
        · simp [hr])
          right_inv := fun v => funext fun r => by simp [(Finset.mem_erase.mp r.2).1] }
        (Equiv.refl _)
    rw [Fintype.expect_equiv e_ow (fun z => ∑ τ : E →+* ℂ, Cf.weight τ q (z.1.1 q))
      (fun v => ∑ τ : E →+* ℂ, Cf.weight τ q (v.1 ⟨q, hq_mem⟩)) (fun _ => rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Finset.expect_const Finset.univ_nonempty]
    exact coord_average (m := fun _ : ↥S_er => r₄) ⟨q, hq_mem⟩ (fun j => ∑ τ : E →+* ℂ, Cf.weight τ q j)
  have hlast : (𝔼 z : OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin n_sub,
        (Module.finrank ℚ E : ℝ) * discount rk D₀ (θ z.2)) =
      (Module.finrank ℚ E : ℝ) * (𝔼 i : Fin n_sub, discount rk D₀ (θ i)) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  rw [hmid, hlast]
  unfold Menu.offset Menu.slope
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  ring

theorem unitWidth_le_log {n d p : ℕ} (hd : d ≤ n) (hp : 1 ≤ p) :
    Shear.unitWidth n d p ≤ Real.log (p : ℝ) := by
  unfold Shear.unitWidth
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hdiv : (d : ℝ) / (n : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hd)
  nlinarith

theorem amount_nonneg' {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (T : Finset (FinPlace K)) (n d a b : ℕ) :
    0 ≤ Pool.amount v T n d a b := by
  unfold Pool.amount Shear.unitWidth
  have h1 : 0 ≤ Real.log (Pool.modulus v T a b : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Pool.modulus_pos v T a b)
  have h2 : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast v.resPrime.property.pos)
  positivity

end SubSliceInfra

end
end Erdos137.FinalPlan
