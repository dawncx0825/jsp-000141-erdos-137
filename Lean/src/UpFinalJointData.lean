import UpFinalJointSub
import UpFinalJointParams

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

theorem joint_bose : Bose := by
  have := Cone.costs
  exact bose

theorem joint_segre : Degree.SegreTheory := by
  have := Cone.costs
  exact Degree.segreTheory

attribute [local instance] joint_bose joint_segre


theorem coordFullTest_cast_pull {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) (top : ℝ) (m_val : ℕ)
    (hloc : (detTapeFleet u₁ F hs).work.env.Local (detTapeFleet u₂ F hs).work.env
      (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) h))) :
    (coordFullTest u₂ F hs top m_val).pull hloc = coordFullTest u₁ F hs top m_val := by
  subst h; exact test_pull_id hloc _

theorem coordOut_cast {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    (y : (detTapeFleet u₁ F hs).work.Y) (i : Fin b) :
    (detTapeFleet u₂ F hs).out PUnit.unit
      (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) h) y) i =
    (detTapeFleet u₁ F hs).out PUnit.unit y i := by
  subst h; rfl

def tapeYCast {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u₁ F hs).work.Y ≃ (detTapeFleet u₂ F hs).work.Y :=
  Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) h)

theorem env_isIso_of_tape_eq {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env
      (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) h)) := by
  subst h; exact isIso_refl _

/-- Main output structure returned by `joint_polar_selection` for `UpFinalPlanSheet.lean`. -/
structure JointSelection {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf}
    {e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)}
    {z_pow : ℕ} {hz_eq : Z + 1 = 2 ^ z_pow}
    [NeZero (rkCard J_sym n_coord)]
    {T T_kit : Finset (FinPlace E)}
    {C₀ H_req D₀_req ε_clean : ℝ}
    {b_start l_step a_step G g τ : ℕ}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p)
    (P : GridPassEnv S.B) (W : WindowPrice.System E) where
  [inst_r₂ : NeZero (r₂Card J_sym n_coord)]
  [inst_r₄ : NeZero (r₄Card J_sym n_coord)]
  [inst_b : NeZero (batch G)]
  sw : SweepScale (S.Cf P) S.k_sel S.B_sw ((G : ℝ) ^ 250) S.cap
  hsw_v : sw.v = S.v_per
  p_sel : Fin G
  x_st : State E (Fin (G ^ 2)) G (r₄Card J_sym n_coord)
  hx : Valid S.B_sw S.H_sel p_sel.val x_st
  hd₀_nn : ∀ r_ow : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀,
    0 ≤ laneBase (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ S.D₁ x_st.step r_ow
  hd₀_le : ∀ r_ow : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀,
    laneBase (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ S.D₁ x_st.step r_ow ≤ 2 * (G : ℝ) ^ 6
  i_sel : Fin (G ^ 2)
  raw : ∀ i : Fin (G ^ 2), RawPacketShift (S.Cf P) S.k_sel (S.packets P) sw (x_st.basal p_sel i).history S.Δ₀_shift
  s₀ : Fin (G ^ 2)
  Y_main : Type
  Y_res : Type
  Y_blank : Type
  [fin_main : Fintype Y_main]
  [ne_main : Nonempty Y_main]
  [fin_res : Fintype Y_res]
  [ne_res : Nonempty Y_res]
  [fin_blank : Fintype Y_blank]
  [ne_blank : Nonempty Y_blank]
  A_main : Env Y_main
  A_res : Env Y_res
  A_blank : Env Y_blank
  hY_main_eq : Y_main = (∀ d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ ×
      Fin (rkCard J_sym n_coord),
    S.coordY P (x_st.basal p_sel s₀).history
      (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord)))))
  hY_res_eq : Y_res = (∀ d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ ×
      Fin (rkCard J_sym n_coord),
    S.coordY P (x_st.basal p_sel s₀).history
      (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2))))
  hY_blank_eq : Y_blank = (∀ d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ ×
      Fin (r₂Card J_sym n_coord),
    S.coordY P (x_st.basal p_sel s₀).history (twinIndex p_sel S.u₀ (d.1, .inr d.2)))
  hmain_same : ∀ (i : Fin (G ^ 2))
    (d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord)),
    TapeSameData
      (S.tape P (x_st.basal p_sel s₀).history (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord)))))
      (S.tape P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord)))))
  hres_tape_eq : ∀ (i : Fin (G ^ 2))
    (d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord)),
    S.tape P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2))) =
      S.tape P (x_st.basal p_sel s₀).history (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2)))
  hblank_tape_eq : ∀ (i : Fin (G ^ 2))
    (d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (r₂Card J_sym n_coord)),
    S.tape P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inr d.2)) =
      S.tape P (x_st.basal p_sel s₀).history (twinIndex p_sel S.u₀ (d.1, .inr d.2))
  V₁ : ∀ i : Fin (G ^ 2), Trial.BlocksShift p_sel S.u₀ (A_main.prod A_res) A_blank (raw i)
  S_main : Fin (G ^ 2) → Fin (τ + 1) → Test E A_main
  res_base : Test E A_res
  res_base_pure : res_base.Pure
  res_mod : ℕ → Test E A_res
  T_blank : ℕ → Test E A_blank
  hA_main_iso : A_main.IsIso
    (Env.pi fun d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord) =>
      S.coordEnv P (x_st.basal p_sel s₀).history
        (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord)))))
    (Equiv.cast hY_main_eq)
  hA_res_iso : A_res.IsIso
    (Env.pi fun d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord) =>
      S.coordEnv P (x_st.basal p_sel s₀).history
        (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2))))
    (Equiv.cast hY_res_eq)
  hS_main_eq : ∀ i l, S_main i l =
    (testPi (A := fun d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord) =>
        S.coordEnv P (x_st.basal p_sel s₀).history
          (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord))))) fun d =>
      (coordFullTest (S.tape P (x_st.basal p_sel i).history
          (twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd (rkCard J_sym n_coord))))) S.F_impl S.hs₀ S.top (S.k_sel l)).pull
        ((hmain_same i d).spec S.F_impl S.hs₀).1.local).pull hA_main_iso.local
  hres_base_eq : res_base =
    (testPi (A := fun d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord) =>
        S.coordEnv P (x_st.basal p_sel s₀).history
          (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2)))) fun d =>
      coordMarkerTest (S.tape P (x_st.basal p_sel s₀).history
        (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2)))) S.F_impl S.hs₀).pull
      hA_res_iso.local
  hres_mod_eq : ∀ m_val, res_mod m_val =
    (testPi (A := fun d : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ × Fin (rkCard J_sym n_coord) =>
        S.coordEnv P (x_st.basal p_sel s₀).history
          (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2)))) fun d =>
      coordModTest (S.tape P (x_st.basal p_sel s₀).history
        (twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd (rkCard J_sym n_coord) d.2)))) S.F_impl S.hs₀ S.top m_val).pull
      hA_res_iso.local
  hV₁_S : ∀ i l, (V₁ i).S l = pairedTest (S_main i l) (res_base + res_mod (S.k_sel l))
  hV₁_T : ∀ i l, (V₁ i).T l = T_blank (S.k_sel l)
  hV₁_active_main : ∀ i u (g_r : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀)
    (j : Fin (rkCard J_sym n_coord)) (ym : Y_main) (yr : Y_res),
    ((V₁ i).split S.hΔ₀_nn).f u (Pi.single (g_r, j.castAdd (rkCard J_sym n_coord)) 1) (ym, yr) =
      S.coordOut P (x_st.basal p_sel i).history
        (twinIndex p_sel S.u₀ (g_r, .inl (j.castAdd (rkCard J_sym n_coord))))
        ((hmain_same i (g_r, j)).equivY S.F_impl S.hs₀ (cast hY_main_eq ym (g_r, j))) u
  hV₁_active_res : ∀ i u (g_r : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀)
    (j : Fin (rkCard J_sym n_coord)) (ym : Y_main) (yr : Y_res),
    ((V₁ i).split S.hΔ₀_nn).f u (Pi.single (g_r, Fin.natAdd (rkCard J_sym n_coord) j) 1) (ym, yr) =
      S.coordOut P (x_st.basal p_sel s₀).history
        (twinIndex p_sel S.u₀ (g_r, .inl (Fin.natAdd (rkCard J_sym n_coord) j)))
        (cast hY_res_eq yr (g_r, j)) u
  hV₁_blank : ∀ i u (g_r : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀)
    (j : Fin (r₂Card J_sym n_coord)) (yb : Y_blank),
    ((V₁ i).split S.hΔ₀_nn).g u (Pi.single (g_r, j) 1) yb =
      S.coordOut P (x_st.basal p_sel s₀).history (twinIndex p_sel S.u₀ (g_r, .inr j))
        (cast hY_blank_eq yb (g_r, j)) u
  hgain_fit :
    let b_v := fun j => (Erdos137.Price.packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)
    let sz := fun τ_e => jointSizes (baseSizes E (Coordinates n_coord J_sym) b_v τ_e ∘ e_rk) (Real.exp (-S.D₀_res))
    let q₀ := fun τ_e x => graphOrder (N := Coordinates n_coord J_sym) (fun j => A.orders j τ_e x)
    ∀ L : Factor E (r₂Card J_sym n_coord),
      IsUnit L ∧ (∀ (τ_e : E →ₐ[ℚ] ℂ) j l, ‖τ_e (L j l : E)‖ ≤ Real.exp ((2 * (G : ℝ)) ^ 2)) →
      ∀ h ∈ orderedBox (r₂Card J_sym n_coord) S.H_sel,
      |(𝔼 l : Fin (τ + 1), mainBill h (rowRate L sz ((S.Cf P).offset p_sel (S.k_sel l)))
          (physicalJet A.m q₀ (Fintype.card (Parts X Z)) e_rk L)) -
        (𝔼 l : Fin (τ + 1), ((V₁ i_sel).split S.hΔ₀_nn).gain W x_st S.D₁ S.H_sel L h l)| ≤ ε_clean
  hCf_offset_eq : ∀ m_val : ℕ,
    (S.Cf P).offset p_sel m_val =
      (Module.finrank ℚ E : ℝ) *
        ((𝔼 w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀,
          (S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (w.1 r))) -
          Real.log (m_val : ℝ))
  res_z : Fin (batch G) × OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ →
    Y_res → (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym) → 𝓞 E
  res_z_typed : ∀ ig, A_res.Typed (Cut.full S.J).J (res_z ig)
  hres_z_eq : ∀ u g_r yr γ,
    res_z (u, g_r) yr γ =
      ∑ g' : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀,
        (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p_sel, x_st.mat r (g_r.1 r) (g'.1 r)) *
          S.coordOut P (x_st.basal p_sel s₀).history
            (twinIndex p_sel S.u₀ (g', .inl (Fin.natAdd (rkCard J_sym n_coord) (e_rk.symm γ))))
            (cast hY_res_eq yr (g', e_rk.symm γ)) u
  res_p : ℕ → Word (subWidth (r₄Card J_sym n_coord) p_sel (rkCard J_sym n_coord)) → ℝ
  res_d : Word (subWidth (r₄Card J_sym n_coord) p_sel (rkCard J_sym n_coord)) → ℝ
  res_base_tr : ℝ
  hres_p_jump : ∀ s' m' w,
    res_p s' w - res_p m' w = (Module.finrank ℚ E : ℝ) * (Real.log (m' : ℝ) - Real.log (s' : ℝ))
  hres_d_avg :
    (∑ ig : Fin (batch G) × OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀,
      (Cut.full S.J).J.mass * laneBase (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ S.D₁ x_st.step ig.2) =
      ((batch G : ℝ) * (Fintype.card (OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀) : ℝ) *
        S.J.mass) * 𝔼 w, res_d w
  hres_residual : ∀ i_idx < τ + 1 + a_step,
    |residualCost W res_base (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
      (fun ig => laneBase (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀ S.D₁ x_st.step ig.2)
      ((G : ℝ) ^ 250) res_p res_d res_base_tr
      ((batch G : ℝ) * (Fintype.card (OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀) : ℝ) *
        S.J.mass)
      (S.k_full i_idx)| ≤ (G : ℝ)

attribute [instance] JointSelection.fin_main JointSelection.ne_main JointSelection.fin_res
  JointSelection.ne_res JointSelection.fin_blank JointSelection.ne_blank

end
end Erdos137.FinalPlan
