import UpFinalStageTime

namespace Erdos137.FinalStage

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration
open Erdos137.Calibration.Edge
open Erdos137.FinalClose
open scoped Classical BigOperators

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

section RowProgramInvariance

theorem xTest_leftBase_read_eq {E X Y : Type} [Field E] [NumberField E]
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {n : ℕ} {I : Type} [Fintype I]
    (P₀ : RowProgram E A B n I) (S : Test E A) (h : Fin n → ℝ)
    (hM : IsUnit P₀.M) (hh : ∀ j, 0 ≤ h j)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (P₀.xTest (P₀.leftBase S) h).read L = (P₀.xTest S h).read L := by
  refine le_antisymm ?_ ?_
  · unfold RowProgram.xTest RowProgram.leftBase
    rw [Test.read_add, Test.read_add, Test.read_add]
    refine sup_le (sup_le le_sup_left ?_) le_sup_right
    refine le_sup_of_le_right ?_
    refine Read.le_iff.mpr fun W x hx => ?_
    have hx' : W.Assigns (fun _ => A) x ∧ ∀ i : I, W.Assigns (fun _ => A) x ∧
        ∀ j : Fin n, W.Assigns (fun _ => A) x ∧
          W.HasTapMod (P₀.c i) (P₀.d i + h j) 0 (fun a ω => P₀.Φ i (P₀.M j) (x a ω)) := by
      simpa only [rowTest, Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
        Finset.mem_univ, forall_true_left] using hx
    have ha : W.Assigns (fun _ => A) x := hx'.1
    have hM_sees : ∀ i : I, ∀ j : Fin n,
        W.HasTapMod (P₀.c i) (P₀.d i + h j) 0 (fun a ω => P₀.Φ i (P₀.M j) (x a ω)) :=
      fun i j => ((hx'.2 i).2 j).2
    have hbasis_sees : ∀ i : I, ∀ k : Fin n,
        W.HasTapMod (P₀.c i) (P₀.d i) 0 (fun a ω => P₀.Φ i (basis k) (x a ω)) := by
      obtain ⟨uM, huM⟩ := hM
      let N : Matrix (Fin n) (Fin n) (𝓞 E) := (uM⁻¹ : (Matrix (Fin n) (Fin n) (𝓞 E))ˣ).val
      have hNM : N * P₀.M = 1 := by
        dsimp only [N]
        rw [← huM]
        exact Units.inv_mul uM
      intro i k
      have hk : basis (K := E) k = ∑ j : Fin n, N k j • P₀.M j := by
        ext l
        have hkl := congrArg (fun M : Matrix (Fin n) (Fin n) (𝓞 E) => M k l) hNM
        rw [Matrix.mul_apply, Matrix.one_apply] at hkl
        simp only [basis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hkl,
          eq_comm]
      have hval : ∀ a ω, P₀.Φ i (basis k) (x a ω) =
          ∑ j : Fin n, N k j * P₀.Φ i (P₀.M j) (x a ω) := by
        intro a ω
        rw [hk, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ j : Fin n,
          W.HasTapMod (P₀.c i) (P₀.d i) 0 (fun a ω => N k j * P₀.Φ i (P₀.M j) (x a ω)) :=
        fun j => ((hM_sees i j).mono (le_add_of_nonneg_right (hh j))).mul_left (N k j)
      have hsum := World.hasTapMod_pointwise_sum (s := (Finset.univ : Finset (Fin n)))
        (x := fun j a ω => N k j * P₀.Φ i (P₀.M j) (x a ω)) (fun j _ => hterm j)
      exact hsum.congr (.of_forall fun a => funext fun ω => (hval a ω).symm)
    simpa only [rowTest, Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
      Finset.mem_univ, forall_true_left] using
      ⟨ha, fun i => ⟨ha, fun k => ⟨ha, hbasis_sees i k⟩⟩⟩
  · unfold RowProgram.xTest RowProgram.leftBase
    rw [Test.read_add, Test.read_add, Test.read_add]
    exact sup_le (le_sup_left.trans le_sup_left) le_sup_right

end RowProgramInvariance

section NoBasalTransfer

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {P : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2 * N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

def seedCleanNoBasal (u : StageRun P A o Z G N s top R) : Test E u.p.signals.env :=
  assemblySeedClean u.p 0

def joinedNoBasal (u : StageRun P A o Z G N s top R) (R₂ : Test E u.A₂) :
    Test E (u.p.signals.env.prod u.A₂) :=
  pairedTest (seedCleanNoBasal u) R₂

private theorem withSide_eq_zero_add {E' X' Y' : Type} [Field E']
    {A' : Env X'} {B' : Env Y'} (T' : Test E' A') (U' : Test E' B') (Q' : Test E' (A'.prod B')) :
    withSide U' Q' T' = withSide U' 0 T' + Q' := by
  unfold withSide
  rw [add_zero, add_assoc]

omit [IsTotallyComplex E] in
private theorem read_assemblySeedClean {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) (Q₁ : Test E p.signals.env)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (assemblySeedClean p Q₁).read L = (assemblySeedClean p 0 + Q₁).read L :=
  congrArg (fun T : Test E p.signals.env => T.read L)
    (withSide_eq_zero_add (assemblySeedCleanBase p) p.U₁ Q₁)

omit [IsTotallyComplex E] in
theorem leftBase_noBasal_read_eq (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk + rk) Z}
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L₀ : Matrix Γ Γ (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L₀ u.d u.B.c (boardValues u.B) u.z)
    (R₂ : Test E u.A₂)
    (hR₂ : ∀ (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ + basal u.hz u.d).read L = u.reserve.read L)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (P₀.leftBase (joinedNoBasal u R₂)).read L = (joinedClean u).read L := by
  let _ := u.finY₂
  let _ := u.neY₂
  have hseed : (seedCleanRun u).read L =
      (seedCleanNoBasal u + basal (boardValues_typed u.B u.ht) u.d).read L := by
    rw [seedCleanRun, seedCleanNoBasal]
    exact read_assemblySeedClean u.p (basal (boardValues_typed u.B u.ht) u.d) L
  have hjoined : (joinedClean u).read L =
      (joinedNoBasal u R₂).read L ⊔
        ((basal (boardValues_typed u.B u.ht) u.d).pull (Env.local_fst (B := u.A₂))).read L ⊔
        ((basal u.hz u.d).pull (Env.local_snd (A := u.p.signals.env))).read L := by
    unfold joinedClean joinedNoBasal pairedTest
    rw [Test.read_add, Test.read_add]
    have hl : ((seedCleanRun u).pull (Env.local_fst (B := u.A₂))).read L =
        ((seedCleanNoBasal u).pull (Env.local_fst (B := u.A₂))).read L ⊔
          ((basal (boardValues_typed u.B u.ht) u.d).pull (Env.local_fst (B := u.A₂))).read L := by
      rw [Test.read_pull, hseed, ← Test.read_pull L (Env.local_fst (B := u.A₂))
        (seedCleanNoBasal u + basal (boardValues_typed u.B u.ht) u.d), map_add, Test.read_add]
    have hr : (u.reserve.pull (Env.local_snd (A := u.p.signals.env))).read L =
        (R₂.pull (Env.local_snd (A := u.p.signals.env))).read L ⊔
          ((basal u.hz u.d).pull (Env.local_snd (A := u.p.signals.env))).read L := by
      rw [Test.read_pull, ← hR₂ v κ L,
        ← Test.read_pull L (Env.local_snd (A := u.p.signals.env)) (R₂ + basal u.hz u.d),
        map_add, Test.read_add]
    rw [hl, hr]
    ac_rfl
  refine le_antisymm ?_ ?_
  · unfold RowProgram.leftBase
    rw [Test.read_add]
    refine sup_le ?_ ?_
    · rw [hjoined]
      exact le_sup_left.trans le_sup_left
    · have hrow : (rowTest P₀.c (fun i j => P₀.Φ i (basis j))
          (fun i j => (P₀.active i _).mono (P₀.c i).le) (fun i _ => P₀.d i)).read L ≤
          (P₀.leftBase (joinedClean u)).read L := by
        unfold RowProgram.leftBase
        rw [Test.read_add]
        exact le_sup_right
      exact hrow.trans (leftBase_joinedClean_read_eq u p_align L).le
  · rw [hjoined]
    unfold RowProgram.leftBase
    rw [Test.read_add]
    refine sup_le (sup_le le_sup_left ?_) ?_
    · refine le_sup_of_le_right ?_
      unfold basal stamp
      rw [map_sum, Test.read_sum]
      refine Finset.sup_le fun i _ => ?_
      rw [map_sum, Test.read_sum]
      refine Finset.sup_le fun l _ => ?_
      let j : Fin (rk + rk) := finSumFinEquiv (Sum.inl (e₀.symm l))
      have hval : ∀ y, P₀.Φ i (basis j) y = boardValues u.B i y.1 l := by
        intro y
        simpa [j, e₀.apply_symm_apply] using p_align.basis_main i (e₀.symm l) y
      have htap : (Test.tap ⟨u.B.c i, fun x => boardValues u.B i x l,
            ((boardValues_typed u.B u.ht i).post fun r => r l), 0⟩ (u.d i)).pull
            (Env.local_fst (B := u.A₂)) =
          Test.tap ⟨P₀.c i, P₀.Φ i (basis j), (P₀.active i _).mono (P₀.c i).le, 0⟩ (P₀.d i) := by
        rw [Test.tap, Test.pull_run]
        refine congrArg₂ Test.tap
          (Tap.ext (congrFun p_align.hc i).symm (funext fun y => (hval y).symm) rfl)
          (congrFun p_align.hd i).symm
      rw [htap]
      unfold rowTest
      rw [Test.read_sum]
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
      rw [Test.read_sum]
      convert Finset.le_sup (Finset.mem_univ j)
      rfl
    · refine le_sup_of_le_right ?_
      unfold basal stamp
      rw [map_sum, Test.read_sum]
      refine Finset.sup_le fun i _ => ?_
      rw [map_sum, Test.read_sum]
      refine Finset.sup_le fun l _ => ?_
      let j : Fin (rk + rk) := finSumFinEquiv (Sum.inr (e₁.symm l))
      have hval : ∀ y, P₀.Φ i (basis j) y = u.z i y.2 l := by
        intro y
        simpa [j, e₁.apply_symm_apply] using p_align.basis_reserve i (e₁.symm l) y
      have htap : (Test.tap ⟨u.B.c i, fun x => u.z i x l,
            ((u.hz i).post fun r => r l), 0⟩ (u.d i)).pull
            (Env.local_snd (A := u.p.signals.env)) =
          Test.tap ⟨P₀.c i, P₀.Φ i (basis j), (P₀.active i _).mono (P₀.c i).le, 0⟩ (P₀.d i) := by
        rw [Test.tap, Test.pull_run]
        refine congrArg₂ Test.tap
          (Tap.ext (congrFun p_align.hc i).symm (funext fun y => (hval y).symm) rfl)
          (congrFun p_align.hd i).symm
      rw [htap]
      unfold rowTest
      rw [Test.read_sum]
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
      rw [Test.read_sum]
      convert Finset.le_sup (Finset.mem_univ j)
      rfl

omit [IsTotallyComplex E] in
theorem xTest_noBasal_read_eq (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk + rk) Z}
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L₀ : Matrix Γ Γ (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L₀ u.d u.B.c (boardValues u.B) u.z)
    (R₂ : Test E u.A₂)
    (hR₂ : ∀ (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ + basal u.hz u.d).read L = u.reserve.read L)
    (h : Fin (rk + rk) → ℝ) (hM : IsUnit P₀.M) (hh : ∀ k, 0 ≤ h k)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (P₀.xTest (joinedNoBasal u R₂) h).read L = (P₀.xTest (joinedClean u) h).read L := by
  let _ := u.finY₂
  let _ := u.neY₂
  calc
    (P₀.xTest (joinedNoBasal u R₂) h).read L
        = (P₀.xTest (P₀.leftBase (joinedNoBasal u R₂)) h).read L :=
            (xTest_leftBase_read_eq P₀ (joinedNoBasal u R₂) h hM hh L).symm
    _   = (P₀.leftBase (joinedNoBasal u R₂)).read L ⊔
            (rowTest P₀.c (fun i j => P₀.Φ i (P₀.M j))
              (fun i j => (P₀.active i _).mono (P₀.c i).le) (fun i j => P₀.d i + h j)).read L := by
            rw [RowProgram.xTest, Test.read_add]
    _   = (joinedClean u).read L ⊔
            (rowTest P₀.c (fun i j => P₀.Φ i (P₀.M j))
              (fun i j => (P₀.active i _).mono (P₀.c i).le) (fun i j => P₀.d i + h j)).read L := by
            rw [leftBase_noBasal_read_eq u p_align R₂ hR₂ L]
    _   = (P₀.xTest (joinedClean u) h).read L := by
            rw [RowProgram.xTest, Test.read_add]

omit [IsTotallyComplex E] in
set_option maxHeartbeats 800000 in
theorem split_gain_eq_cleanIncome_noBasal
    {b : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk + rk) + (rk + rk))}
    (u : StageRun P A o (Fin b × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀) G N s top R)
    [Fintype u.Y₂]
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk + rk)
      (Fin b × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L_mat : Matrix Γ Γ (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L_mat u.d u.B.c (boardValues u.B) u.z)
    (R₂ : Test E u.A₂)
    (hR₂ : ∀ (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ + basal u.hz u.d).read L = u.reserve.read L)
    (hM : IsUnit P₀.M)
    {Λ : Type} {Y_act Y_blank : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (F : Split E Λ (A_act.prod u.A₂) A_blank b p_idx u₀)
    {σ : Type} (x : State E σ G ((rk + rk) + (rk + rk))) (D₁ H : ℝ)
    (L₀ : Factor E (rk + rk)) (h : Fin (rk + rk) → ℝ) (hh : ∀ k, 0 ≤ h k) (j : Λ)
    (π₁ : Y_act → u.p.signals.S) (hf₁ : A_act.Local u.p.signals.env π₁)
    (hcost : ∀ T : Test E (u.p.signals.env.prod u.A₂),
      P.C.cost (T.pull (local_prod_fst (A₂ := u.A₂) hf₁)) = P.C.cost T)
    (hs_scale : F.scale = u.p.signals.scale)
    (hs_S : F.S j = (joinedNoBasal u R₂).pull (local_prod_fst (A₂ := u.A₂) hf₁))
    (hs_c : ∀ i, F.c i.1 = P₀.c i)
    (hs_d : ∀ i, laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁ x.step i.2 = P₀.d i)
    (hs_M : P₀.M = L₀)
    (hs_Phi : ∀ i v y, (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 v)) y = P₀.Φ i v (π₁ y.1, y.2)) :
    F.gain P x D₁ H L₀ h j = cleanIncome u P₀ h := by
  let _ := u.neY₂
  let hloc := local_prod_fst (A₂ := u.A₂) hf₁
  have hx : (F.program x D₁ L₀ 0 (evenDepth (rk + rk) H)).xTest (F.S j) h =
      (P₀.xTest (joinedNoBasal u R₂) h).pull hloc := by
    unfold RowProgram.xTest rowTest
    rw [hs_S, map_add, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · change (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 (L₀ l))) y = P₀.Φ i (P₀.M l) (π₁ y.1, y.2)
      rw [hs_M, hs_Phi]
    · exact congrArg (· + h l) (hs_d i)
  have hlb : (F.program x D₁ 0 0 0).leftBase (F.S j) =
      (P₀.leftBase (joinedNoBasal u R₂)).pull hloc := by
    unfold RowProgram.leftBase rowTest
    rw [hs_S, map_add, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · exact hs_Phi i (basis l) y
    · exact hs_d i
  have hcx : P.C.cost (P₀.xTest (joinedNoBasal u R₂) h) = P.C.cost (P₀.xTest (joinedClean u) h) :=
    P.C_transfer.cost_congr fun L => xTest_noBasal_read_eq u p_align R₂ hR₂ h hM hh L
  have hcl : P.C.cost (P₀.leftBase (joinedNoBasal u R₂)) = P.C.cost (joinedClean u) :=
    P.C_transfer.cost_congr fun L => leftBase_noBasal_read_eq u p_align R₂ hR₂ L
  dsimp only [Split.gain, Split.take, Split.leftPay]
  rw [hx, hlb, hcost, hcost, hcx, hcl, hs_scale, cleanIncome, sub_div]

end NoBasalTransfer

section NoBasalAtTime

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} {hr : r ^ 2 = 3} {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
  {rows : Whole m k → Coordinates (2 * N) (Whole m k) → E}
  {d : Whole m k → ℕ}
  {H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E}
  {hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c)}
  {T : Finset (FinPlace E)}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2 * N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

set_option maxHeartbeats 800000 in
theorem stageRun_atTime_of_split_fit_noBasal
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w radius C ξ ε' err : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G y : ℕ} {δ : Type} [Fintype δ] {d_band : δ → Band} {r' : δ → Parts X Y} {θ : ℝ}
    (hd_band : (∑ j, (d_band j).len) + Fintype.card δ * (Real.log t + 3) ≤ (G : ℝ) ^ 80)
    (S : Signals (Whole m k) E X Y G) (hS_wid : S.widths hζ V fee D y)
    {b_s : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk + rk) + (rk + rk))}
    (τ : ℕ) (b : ℕ → ℕ) (hb_ne : ∀ n, NeZero (b n))
    (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ + 1),
      StageRun P₀.P A o (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
        G N (b j) ps.top ps.R)
    [∀ j, Fintype (u j).Y₂]
    (hu_sig : ∀ j, (u j).p.signals = S)
    (h_dvd : ∀ j : Fin (τ + 1), b j * (Carry.support T) ^ l ∣ b (j.val + res.a))
    (h_log : ∀ j : Fin (τ + 1), Real.log (b j) ≤ radius * (G : ℝ) ^ 40)
    (h_units : ∀ j : Fin (τ + 1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (h_budget : ∀ j, Nonempty ((u j).Budget C))
    (h_input : ∀ j, Nonempty (u j).Input)
    (h_old : ∀ j, Nonempty (OldLayout hζ V U fee D A d_band r' θ (u j).p))
    (h_gap : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val + res.a)) v)
    (h_fee : ∀ j, S.κ * (u j).c.aux.fee ≤ err / 4 * S.scale)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (R₂ : ∀ j : Fin (τ + 1), Test E (u j).A₂)
    (hR₂ : ∀ j (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ j + basal (u j).hz (u j).d).read L = (u j).reserve.read L)
    {Λ_s Y_act Y_blank σ_s : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (j_map : Fin (τ + 1) → Λ_s)
    (F_m : ∀ v ∈ T, ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (F_p : ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (x_st : State E σ_s G ((rk + rk) + (rk + rk)))
    (D₁_s H_s : ℝ)
    (L_m : ∀ v ∈ T, Fin (τ + 1) → Factor E (rk + rk))
    (L_p : Fin (τ + 1) → Factor E (rk + rk))
    (π₁ : ∀ j : Fin (τ + 1), Y_act → (u j).p.signals.S)
    (hf₁ : ∀ j : Fin (τ + 1), A_act.Local (u j).p.signals.env (π₁ j))
    (hcost : ∀ j (T₀ : Test E ((u j).p.signals.env.prod (u j).A₂)),
      P₀.P.C.cost (T₀.pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j))) = P₀.P.C.cost T₀)
    (hsm_scale : ∀ v (hv : v ∈ T) j, (F_m v hv j).scale = (u j).p.signals.scale)
    (hsp_scale : ∀ j, (F_p j).scale = (u j).p.signals.scale)
    (hsm_S : ∀ v (hv : v ∈ T) j,
      (F_m v hv j).S (j_map j) = (joinedNoBasal (u j) (R₂ j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j)))
    (hsp_S : ∀ j,
      (F_p j).S (j_map j) = (joinedNoBasal (u j) (R₂ j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j)))
    (hsm_c : ∀ v (hv : v ∈ T) j i', (F_m v hv j).c i'.1 = (Pm v hv j).c i')
    (hsp_c : ∀ j i', (F_p j).c i'.1 = (Pp j).c i')
    (hsm_d : ∀ v (hv : v ∈ T) j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pm v hv j).d i')
    (hsp_d : ∀ j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pp j).d i')
    (hsm_M : ∀ v (hv : v ∈ T) j, (Pm v hv j).M = L_m v hv j)
    (hsp_M : ∀ j, (Pp j).M = L_p j)
    (hsm_Phi : ∀ v (hv : v ∈ T) j i' v' y',
      ((F_m v hv j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pm v hv j).Φ i' v' (π₁ j y'.1, y'.2))
    (hsp_Phi : ∀ j i' v' y',
      ((F_p j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pp j).Φ i' v' (π₁ j y'.1, y'.2))
    {δ_mass ε_clean : ℝ} (hδ : 0 < δ_mass)
    (hsplit_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))| ≤ ε_clean)
    (hsplit_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o
      (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
    StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
      hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y ps.R
      d_band r' θ := by
  refine stageRun_atTime_of_gain_fit facts P₀ ps hd_band S hS_wid
    (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
    τ b hb_ne res u hu_sig h_dvd h_log h_units h_budget h_input h_old h_gap h_fee e₀ e₁
    Pm Pp am ap
    (fun v hv j h => (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))
    (fun j h => (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))
    ?_ ?_ hδ hsplit_m hsplit_p hε' herr
  · intro v hv j h hh
    have hm_unit : IsUnit (Pm v hv j).M := by
      rw [(am v hv j).matrix]
      exact placed_unit (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (by
          convert hot_det (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
            (graphRows rows d H hi))
    have hnn : ∀ k', 0 ≤ h k' := fun k' => (hh.2 k').1
    exact split_gain_eq_cleanIncome_noBasal (u j) (Pm v hv j) (am v hv j)
      (R₂ j) (hR₂ j) hm_unit (F_m v hv j) x_st D₁_s H_s (L_m v hv j) h hnn
      (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsm_scale v hv j) (hsm_S v hv j) (hsm_c v hv j) (hsm_d v hv j) (hsm_M v hv j)
      (hsm_Phi v hv j)
  · intro j h hh
    have hp_unit : IsUnit (Pp j).M := by
      rw [(ap j).matrix]
      exact placed_unit (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (by convert pure_det (graphRows rows d H hi))
    have hnn : ∀ k', 0 ≤ h k' := fun k' => (hh.2 k').1
    exact split_gain_eq_cleanIncome_noBasal (u j) (Pp j) (ap j)
      (R₂ j) (hR₂ j) hp_unit (F_p j) x_st D₁_s H_s (L_p j) h hnn
      (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsp_scale j) (hsp_S j) (hsp_c j) (hsp_d j) (hsp_M j)
      (hsp_Phi j)

end NoBasalAtTime

section KroneckerStamp

private def otherWordsEquiv {G d_w : ℕ} (p : Fin G) (t : Fin d_w) :
    OtherWords (m := fun _ : Fin G => d_w) p t ≃
      (↥((Finset.univ : Finset (Fin G)).erase p) → Fin d_w) where
  toFun g r := g.val r.1
  invFun v := ⟨fun r => if hr : r = p then t else v ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩,
    by simp⟩
  left_inv g := by
    apply Subtype.ext
    funext r
    rcases eq_or_ne r p with rfl | hr
    · simp [g.prop]
    · simp [hr]
  right_inv v := by
    funext r
    have hr : r.1 ≠ p := (Finset.mem_erase.mp r.2).1
    simp [hr]

theorem mod_res_read_eq_stamp_of_isUnit
    {E Y₂ : Type} [Field E] [NumberField E] [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂}
    {b G d_w : ℕ} {p : Fin G} {t : Fin d_w} {Γ_t : Type} [Fintype Γ_t]
    (M : Fin G → Matrix (Fin d_w) (Fin d_w) (𝓞 E))
    (hM : ∀ r : Fin G, r ≠ p → IsUnit (M r))
    (c₀ : Fin b → Cut)
    (raw : Fin b → OtherWords (m := fun _ : Fin G => d_w) p t → Γ_t → Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y))
    {z : Fin b × OtherWords (m := fun _ : Fin G => d_w) p t → Y₂ → Γ_t → 𝓞 E}
    (hz : ∀ i, A₂.Typed (c₀ i.1).I (z i))
    (heq : ∀ u_b g y l,
      z (u_b, g) y l =
        ∑ q' : OtherWords (m := fun _ : Fin G => d_w) p t,
          (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p, M r (g.val r) (q'.val r)) *
            raw u_b q' l y)
    (s : ℕ) (H : ℝ) {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (∑ u_b : Fin b, ∑ q' : OtherWords (m := fun _ : Fin G => d_w) p t, ∑ l : Γ_t,
      Test.tap ⟨c₀ u_b, fun y => raw u_b q' l y, hraw u_b q' l, s⟩ H).read L =
    (∑ i : Fin b × OtherWords (m := fun _ : Fin G => d_w) p t, stamp (hz i) H s).read L := by
  let S_idx := (Finset.univ : Finset (Fin G)).erase p
  let K_mat : OtherWords (m := fun _ : Fin G => d_w) p t →
      OtherWords (m := fun _ : Fin G => d_w) p t → 𝓞 E :=
    fun g q' => ∏ r ∈ S_idx, M r (g.val r) (q'.val r)
  let M_inv : Fin G → Matrix (Fin d_w) (Fin d_w) (𝓞 E) :=
    fun r => if hr : r ≠ p then ((hM r hr).unit⁻¹ : (Matrix (Fin d_w) (Fin d_w) (𝓞 E))ˣ).val else 1
  let K_inv : OtherWords (m := fun _ : Fin G => d_w) p t →
      OtherWords (m := fun _ : Fin G => d_w) p t → 𝓞 E :=
    fun q' g => ∏ r ∈ S_idx, M_inv r (q'.val r) (g.val r)
  have hM_inv : ∀ r : Fin G, r ≠ p → M_inv r * M r = 1 := by
    intro r hr
    dsimp only [M_inv]
    split_ifs
    exact Units.inv_mul (hM r hr).unit
  have hkronecker : ∀ q₀ q₁ : OtherWords (m := fun _ : Fin G => d_w) p t,
      (∑ g : OtherWords (m := fun _ : Fin G => d_w) p t, K_inv q₀ g * K_mat g q₁) =
        if q₀ = q₁ then 1 else 0 := by
    intro q₀ q₁
    let f_e : ↥S_idx → Fin d_w → 𝓞 E :=
      fun r x => M_inv r.1 (q₀.val r.1) x * M r.1 x (q₁.val r.1)
    have hsum_eq : (∑ g : OtherWords (m := fun _ : Fin G => d_w) p t, K_inv q₀ g * K_mat g q₁) =
        ∏ r : ↥S_idx, ∑ x : Fin d_w, f_e r x := by
      rw [Fintype.prod_sum f_e]
      rw [← Equiv.sum_comp (otherWordsEquiv p t) (fun v => ∏ r : ↥S_idx, f_e r (v r))]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [K_inv, K_mat]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S_idx]
      rfl
    rw [hsum_eq]
    have hrow : ∀ r : ↥S_idx,
        (∑ x : Fin d_w, f_e r x) = if q₀.val r.1 = q₁.val r.1 then (1 : 𝓞 E) else 0 := by
      intro r
      have hr : r.1 ≠ p := (Finset.mem_erase.mp r.2).1
      have hmul := congrArg (fun A : Matrix (Fin d_w) (Fin d_w) (𝓞 E) => A (q₀.val r.1) (q₁.val r.1))
        (hM_inv r.1 hr)
      simpa only [f_e, Matrix.mul_apply, Matrix.one_apply] using hmul
    simp_rw [hrow]
    by_cases hqq : q₀ = q₁
    · subst hqq
      simp
    · simp only [hqq, ite_false]
      have hex : ∃ r : ↥S_idx, q₀.val r.1 ≠ q₁.val r.1 := by
        by_contra hnone
        push Not at hnone
        apply hqq
        apply Subtype.ext
        funext r
        by_cases hr : r = p
        · subst hr
          exact q₀.prop.trans q₁.prop.symm
        · exact hnone ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  refine le_antisymm ?_ ?_
  · refine Read.le_iff.mpr fun W x hx => ?_
    have hx' : W.Assigns (fun _ => A₂) x ∧
        ∀ i : Fin b × OtherWords (m := fun _ : Fin G => d_w) p t,
          W.Assigns (fun _ => A₂) x ∧
            ∀ l : Γ_t, W.Assigns (fun _ => A₂) x ∧
              W.HasTapMod (c₀ i.1) H s (fun a ω => z i (x a ω) l) := by
      simpa only [stamp, Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
        Finset.mem_univ, forall_true_left] using hx
    have ha : W.Assigns (fun _ => A₂) x := hx'.1
    have hz_sees : ∀ u_b : Fin b, ∀ g : OtherWords (m := fun _ : Fin G => d_w) p t, ∀ l : Γ_t,
        W.HasTapMod (c₀ u_b) H s (fun a ω => z (u_b, g) (x a ω) l) :=
      fun u_b g l => ((hx'.2 (u_b, g)).2 l).2
    have hraw_sees : ∀ u_b : Fin b, ∀ q₀ : OtherWords (m := fun _ : Fin G => d_w) p t, ∀ l : Γ_t,
        W.HasTapMod (c₀ u_b) H s (fun a ω => raw u_b q₀ l (x a ω)) := by
      intro u_b q₀ l
      have hval : ∀ a ω, raw u_b q₀ l (x a ω) =
          ∑ g : OtherWords (m := fun _ : Fin G => d_w) p t, K_inv q₀ g * z (u_b, g) (x a ω) l := by
        intro a ω
        symm
        calc
          ∑ g, K_inv q₀ g * z (u_b, g) (x a ω) l
              = ∑ g, K_inv q₀ g * ∑ q₁, K_mat g q₁ * raw u_b q₁ l (x a ω) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [heq u_b g (x a ω) l]
          _   = ∑ g, ∑ q₁, (K_inv q₀ g * K_mat g q₁) * raw u_b q₁ l (x a ω) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q₁ _ => by rw [mul_assoc]
          _   = ∑ q₁, (∑ g, K_inv q₀ g * K_mat g q₁) * raw u_b q₁ l (x a ω) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q₁ _ => by rw [← Finset.sum_mul]
          _   = ∑ q₁, (if q₀ = q₁ then (1 : 𝓞 E) else 0) * raw u_b q₁ l (x a ω) := by
                  refine Finset.sum_congr rfl fun q₁ _ => by rw [hkronecker q₀ q₁]
          _   = raw u_b q₀ l (x a ω) := by
                  simp
      have hterm : ∀ g : OtherWords (m := fun _ : Fin G => d_w) p t,
          W.HasTapMod (c₀ u_b) H s (fun a ω => K_inv q₀ g * z (u_b, g) (x a ω) l) :=
        fun g => (hz_sees u_b g l).mul_left (K_inv q₀ g)
      have hsum := World.hasTapMod_pointwise_sum
        (s := (Finset.univ : Finset (OtherWords (m := fun _ : Fin G => d_w) p t)))
        (x := fun g a ω => K_inv q₀ g * z (u_b, g) (x a ω) l) (fun g _ => hterm g)
      exact hsum.congr (.of_forall fun a => funext fun ω => (hval a ω).symm)
    simpa only [Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
      Finset.mem_univ, forall_true_left] using
      ⟨ha, fun u_b => ⟨ha, fun q₀ => ⟨ha, fun l => ⟨ha, hraw_sees u_b q₀ l⟩⟩⟩⟩
  · refine Read.le_iff.mpr fun W x hx => ?_
    have hx' : W.Assigns (fun _ => A₂) x ∧
        ∀ u_b : Fin b, W.Assigns (fun _ => A₂) x ∧
          ∀ q' : OtherWords (m := fun _ : Fin G => d_w) p t,
            W.Assigns (fun _ => A₂) x ∧
              ∀ l : Γ_t, W.Assigns (fun _ => A₂) x ∧
                W.HasTapMod (c₀ u_b) H s (fun a ω => raw u_b q' l (x a ω)) := by
      simpa only [Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
        Finset.mem_univ, forall_true_left] using hx
    have ha : W.Assigns (fun _ => A₂) x := hx'.1
    have hraw_sees : ∀ u_b : Fin b, ∀ q' : OtherWords (m := fun _ : Fin G => d_w) p t, ∀ l : Γ_t,
        W.HasTapMod (c₀ u_b) H s (fun a ω => raw u_b q' l (x a ω)) :=
      fun u_b q' l => (((hx'.2 u_b).2 q').2 l).2
    have hz_sees : ∀ i : Fin b × OtherWords (m := fun _ : Fin G => d_w) p t, ∀ l : Γ_t,
        W.HasTapMod (c₀ i.1) H s (fun a ω => z i (x a ω) l) := by
      rintro ⟨u_b, g⟩ l
      have hterm : ∀ q' : OtherWords (m := fun _ : Fin G => d_w) p t,
          W.HasTapMod (c₀ u_b) H s (fun a ω => K_mat g q' * raw u_b q' l (x a ω)) :=
        fun q' => (hraw_sees u_b q' l).mul_left (K_mat g q')
      have hsum := World.hasTapMod_pointwise_sum
        (s := (Finset.univ : Finset (OtherWords (m := fun _ : Fin G => d_w) p t)))
        (x := fun q' a ω => K_mat g q' * raw u_b q' l (x a ω)) (fun q' _ => hterm q')
      exact hsum.congr (.of_forall fun a => funext fun ω => (heq u_b g (x a ω) l).symm)
    simpa only [stamp, Test.read_sum, Test.read_tap, World.sees_finset_sup, Tap.sees_read,
      Finset.mem_univ, forall_true_left] using
      ⟨ha, fun i => ⟨ha, fun l => ⟨ha, hz_sees i l⟩⟩⟩

end KroneckerStamp

end

end Erdos137.FinalStage

#print axioms Erdos137.FinalStage.xTest_leftBase_read_eq
#print axioms Erdos137.FinalStage.seedCleanNoBasal
#print axioms Erdos137.FinalStage.joinedNoBasal
#print axioms Erdos137.FinalStage.leftBase_noBasal_read_eq
#print axioms Erdos137.FinalStage.xTest_noBasal_read_eq
#print axioms Erdos137.FinalStage.split_gain_eq_cleanIncome_noBasal
#print axioms Erdos137.FinalStage.stageRun_atTime_of_split_fit_noBasal
#print axioms Erdos137.FinalStage.mod_res_read_eq_stamp_of_isUnit
