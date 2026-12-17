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

/-- `playProj` is a uniform-fiber projection: averaging `g (playProj u ds x)` over
`x : (Output.play u ds).X` equals averaging `g x₀` over `x₀ : u.X`. -/
theorem expect_playProj {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (g : u.X → ℝ) :
    (letI := Fintype.ofFinite (Output.play u ds).X;
     𝔼 x : (Output.play u ds).X, g (playProj u ds x)) =
      (letI := Fintype.ofFinite u.X; 𝔼 x₀ : u.X, g x₀) := by
  induction ds generalizing u with
  | nil => rfl
  | cons a ds ih =>
    have hstep := ih (Output.append u a) (fun z => g z.1)
    change (letI := Fintype.ofFinite (Output.play (Output.append u a) ds).X;
      𝔼 x : (Output.play (Output.append u a) ds).X, g ((playProj (Output.append u a) ds x).1)) = _
    rw [hstep]
    let _ : Fintype u.X := Fintype.ofFinite u.X
    let _ : Fintype (Alphabet.Letters a.s) := Fintype.ofFinite (Alphabet.Letters a.s)
    have _ : Nonempty (Alphabet.Letters a.s) :=
      (Output.append u a).neX.map Prod.snd
    have huniv : @Finset.univ (u.X × Alphabet.Letters a.s) (Fintype.ofFinite _) =
        (Finset.univ : Finset u.X) ×ˢ (Finset.univ : Finset (Alphabet.Letters a.s)) := by
      ext ⟨x₀, l₀⟩; simp
    change (@Finset.univ (u.X × Alphabet.Letters a.s) (Fintype.ofFinite _)).expect
        (fun z => g z.1) = _
    rw [huniv, Finset.expect_product]
    refine Finset.expect_congr rfl fun x₀ _ => ?_
    exact Finset.expect_const Finset.univ_nonempty (g x₀)

private theorem playProj_append_cast {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (l₁ l₂ : List (Pass K ι p t))
    (x : (Output.play (Output.play u l₁) l₂).X) :
    playProj u (l₁ ++ l₂) (cast (congrArg Tape.X (play_append u l₁ l₂).symm) x) =
      playProj u l₁ (playProj (Output.play u l₁) l₂ x) := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons a l₁ ih => exact congrArg Prod.fst (ih (Output.append u a) x)

private theorem play_f_cast {K ι : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t : ℝ} {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂) (j : ι) (x : u₂.X) :
    u₁.f j (cast (congrArg Tape.X h.symm) x) = u₂.f j x := by
  subst h; rfl

/-- Relation between `playErr` on `l₁ ++ l₂` and `playErr` on `l₁`, `l₂`. -/
private theorem playErr_append_eq {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (l₁ l₂ : List (Pass K ι p t)) (j : ι)
    (x : (Output.play (Output.play u l₁) l₂).X) :
    playErr u (l₁ ++ l₂) j (cast (congrArg Tape.X (play_append u l₁ l₂).symm) x) =
      playFactor l₂ j * playErr u l₁ j (playProj (Output.play u l₁) l₂ x) +
        playErr (Output.play u l₁) l₂ j x := by
  have h1 := play_affine (Output.play u l₁) l₂ j x
  rw [play_affine u l₁ j (playProj (Output.play u l₁) l₂ x)] at h1
  have h2 := play_affine u (l₁ ++ l₂) j (cast (congrArg Tape.X (play_append u l₁ l₂).symm) x)
  rw [play_f_cast (play_append u l₁ l₂) j x,
      playProj_append_cast u l₁ l₂ x,
      playFactor_append] at h2
  linear_combination h1 - h2

/-- Block-flattened `playErr` norm bound matching `play_blocks_norm_le`. -/
theorem play_blocks_playErr_norm_le {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u₀ : Tape K ι S t) (blocks : List (List (Pass K ι p t))) (j : ι) (τ : K →+* ℂ)
    (E_b : List (Pass K ι p t) → ℝ)
    (hE0 : ∀ B ∈ blocks, 0 ≤ E_b B)
    (hInt : ∀ B ∈ blocks, ∃ z : ℤ, 1 ≤ z.natAbs ∧ playFactor B j = (z : 𝓞 K))
    (hErr : ∀ B ∈ blocks, ∀ (u : Tape K ι S t) (x : (Output.play u B).X),
      ‖τ ((playErr u B j x : 𝓞 K) : K)‖ ≤ E_b B) :
    ∀ x : (Output.play u₀ blocks.flatten).X,
      ‖τ ((playErr u₀ blocks.flatten j x : 𝓞 K) : K)‖ ≤
        ‖τ ((playFactor blocks.flatten j : 𝓞 K) : K)‖ * (blocks.map E_b).sum := by
  induction blocks generalizing u₀ with
  | nil =>
    intro x
    simp [playErr]
  | cons B bs ih =>
    have hE_B : 0 ≤ E_b B := hE0 B (List.mem_cons_self ..)
    have hE_bs : ∀ B' ∈ bs, 0 ≤ E_b B' := fun B' hB' => hE0 B' (List.mem_cons_of_mem B hB')
    have hE_bs_sum : 0 ≤ (bs.map E_b).sum :=
      List.sum_nonneg (by intro r hr; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hr; exact hE_bs B' hB')
    obtain ⟨zB, hzB, hB_fac⟩ := hInt B (List.mem_cons_self ..)
    have hzB_ge_one : 1 ≤ ‖τ ((playFactor B j : 𝓞 K) : K)‖ := by
      have htmp : ‖τ ((playFactor B j : 𝓞 K) : K)‖ = |(zB : ℝ)| := by simp [hB_fac]
      rw [htmp]
      have hnz : zB ≠ 0 := fun h0 => by simp [h0] at hzB
      exact_mod_cast Int.one_le_abs hnz
    have hrec := ih (Output.play u₀ B) hE_bs
      (fun B' hB' => hInt B' (List.mem_cons_of_mem B hB'))
      (fun B' hB' => hErr B' (List.mem_cons_of_mem B hB'))
    intro x
    let heq := play_append u₀ B bs.flatten
    let x' : (Output.play (Output.play u₀ B) bs.flatten).X := cast (congrArg Tape.X heq) x
    have hx_cast : cast (congrArg Tape.X heq.symm) x' = x := by simp [x']
    have hpe := playErr_append_eq u₀ B bs.flatten j x'
    rw [hx_cast] at hpe
    change ‖τ ((playErr u₀ (B ++ bs.flatten) j x : 𝓞 K) : K)‖ ≤ _
    rw [hpe]
    simp only [map_add, map_mul, List.flatten_cons, List.map_cons, List.sum_cons, playFactor_append]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ *
          ‖τ ((playErr u₀ B j (playProj (Output.play u₀ B) bs.flatten x') : 𝓞 K) : K)‖ ≤
        ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ * E_b B :=
      mul_le_mul_of_nonneg_left (hErr B (List.mem_cons_self ..) u₀ _) (norm_nonneg _)
    have h2 : ‖τ ((playErr (Output.play u₀ B) bs.flatten j x' : 𝓞 K) : K)‖ ≤
        ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ * (bs.map E_b).sum :=
      hrec x'
    have h3 : E_b B + (bs.map E_b).sum ≤
        ‖τ ((playFactor B j : 𝓞 K) : K)‖ * (E_b B + (bs.map E_b).sum) :=
      le_mul_of_one_le_left (add_nonneg hE_B hE_bs_sum) hzB_ge_one
    calc ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ *
            ‖τ ((playErr u₀ B j (playProj (Output.play u₀ B) bs.flatten x') : 𝓞 K) : K)‖ +
          ‖τ ((playErr (Output.play u₀ B) bs.flatten j x' : 𝓞 K) : K)‖
        ≤ ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ * (E_b B + (bs.map E_b).sum) := by
          linarith only [h1, h2]
      _ ≤ ‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ *
            (‖τ ((playFactor B j : 𝓞 K) : K)‖ * (E_b B + (bs.map E_b).sum)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = (‖τ ((playFactor bs.flatten j : 𝓞 K) : K)‖ * ‖τ ((playFactor B j : 𝓞 K) : K)‖) *
            (E_b B + (bs.map E_b).sum) := by ring

/-- Explicit `coordSeq` `playErr` norm bound matching `GridPassEnv.coordTape_f_norm_le`. -/
theorem coordSeq_playErr_norm_le
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (u₀ : Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (y : Parts X Z) (i_k : Fin n_kit) (τ : E →+* ℂ)
    (x : (Output.play u₀ (coordSeq P.jointPasses a q)).X) :
    ‖τ ((playErr u₀ (coordSeq P.jointPasses a q) (y, i_k) x : 𝓞 E) : E)‖ ≤
      |(B.coordProd a q y : ℝ)| *
        ((G : ℝ) * (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
          (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
          (Real.exp R_p * basisSumSup E))) := by
  let E_max : ℝ := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
    (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
    (Real.exp R_p * basisSumSup E)
  have hE_nn : 0 ≤ E_max :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
      (mul_nonneg (Real.exp_pos _).le (basisSumSup_nonneg E))
  let blocks : List (List (Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top)) :=
    (List.finRange G).map fun r =>
      match a r with
      | none => []
      | some z => P.jointPasses r z (q r)
  have hflat : coordSeq P.jointPasses a q = blocks.flatten := by
    have haux : ∀ k : ℕ, k ≤ G →
        Joint.run (fun i s ys => ys ++ P.jointPasses i s (q i)) [] a k =
          (((List.finRange G).take k).map fun r =>
            match a r with | none => [] | some z => P.jointPasses r z (q r)).flatten := by
      intro k hk
      induction k with
      | zero => simp [Joint.run]
      | succ k ih =>
        have hklt : k < G := Nat.lt_of_succ_le hk
        have hlen : k < (List.finRange G).length := by simpa using hklt
        rw [List.take_succ_eq_append_getElem hlen, List.map_append, List.flatten_append,
          List.map_singleton, List.flatten_singleton]
        have hget : (List.finRange G)[k] = ⟨k, hklt⟩ := by simp
        rw [hget, Joint.run]
        simp only [hklt, ↓reduceDIte]
        cases a ⟨k, hklt⟩ <;> simp [ih (Nat.le_of_lt hklt)]
    have hG := haux G le_rfl
    have htake : (List.finRange G).take G = List.finRange G :=
      List.take_of_length_le (by simp)
    rw [htake] at hG
    exact hG
  have hpf : playFactor blocks.flatten (y, i_k) = (B.coordProd a q y : 𝓞 E) := by
    rw [← hflat]
    exact P.coordSeq_playFactor_eq a q y i_k
  have hnorm_fac : ‖τ ((playFactor blocks.flatten (y, i_k) : 𝓞 E) : E)‖ =
      |(B.coordProd a q y : ℝ)| := by
    rw [hpf]
    have hcast : ((B.coordProd a q y : 𝓞 E) : E) = (B.coordProd a q y : E) := by norm_cast
    rw [hcast, map_intCast, Complex.norm_intCast]
  have hsum_le : (blocks.map (fun _ => E_max)).sum ≤ (G : ℝ) * E_max := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hbl : blocks.length = G := by simp [blocks]
    rw [hbl]
  revert x
  rw [hflat]
  intro x
  have hpb := play_blocks_playErr_norm_le u₀ blocks (y, i_k) τ (fun _ => E_max)
    (fun _ _ => hE_nn)
    (fun blk hmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      cases a r with
      | none => exact ⟨1, le_rfl, by simp [playFactor]⟩
      | some z =>
        exact ⟨B.jointFactor y (symOf B.e_rk (q r)),
          B.jointFactor_natAbs_pos y _, P.jointPasses_playFactor_eq r z (q r) y i_k⟩)
    (fun blk hmem u => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      cases a r with
      | none =>
        intro x'
        simp [playErr, hE_nn]
      | some z =>
        intro x'
        refine (P.jointPasses_playErr_norm_le hRp_nn hR_s hR_a u r z (q r) (y, i_k) x' τ).trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (basisSum_le_basisSumSup τ) (Real.exp_pos R_p).le)
          (by positivity))
    x
  rw [hnorm_fac] at hpb
  exact hpb.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))

/-- Young's inequality on complex norms: `‖u + v‖^2 ≤ (1 + δ) ‖u‖^2 + (1 + 1 / δ) ‖v‖^2` for `δ > 0`. -/
theorem norm_add_sq_le_mul (u v : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + 1 / δ) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : δ * ((1 + δ) * ‖u‖ ^ 2 + (1 + 1 / δ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) =
      (δ * ‖u‖ - ‖v‖) ^ 2 := by
    field_simp [hδ.ne']
    ring
  have hnn : 0 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + 1 / δ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 := by
    have : 0 ≤ δ * ((1 + δ) * ‖u‖ ^ 2 + (1 + 1 / δ) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) := by
      rw [hsq2]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hδ
  linarith only [hsq1, hnn]

/-- Full `Width.ms` expectation bound on `coordTape init₀ P.jointPasses a q`, absorbing `playErr`
into an extra `(G : ℝ) ^ (-2 : ℤ)` exponent slack without square roots. -/
theorem coordTape_ms_expect_le
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc d_kit : ℕ} [NeZero M] [NeZero n_kit]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ C_kit : ℝ}
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_kit}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z n_kit d_kit C_kit ((G : ℝ) ^ (-2 : ℤ)))
    {f_sec : Parts X Z → Sector}
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hG_pos : 0 < G)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z)
    (herr_small :
      let E_max := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
        (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
        (Real.exp R_p * basisSumSup E)
      let A_q := Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X) Z * d_kit)
        (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q)
      (1 + (G : ℝ) ^ 2) * ((G : ℝ) * E_max) ^ 2 ≤
        (G : ℝ) ^ (-2 : ℤ) *
          Real.exp (portion y * A_q + Width.sphereTerm E + (G : ℝ) ^ (-2 : ℤ)) ^ 2) :
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let T_q := coordTape init₀ P.jointPasses a q
    let A_q := Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X) Z * d_kit)
      (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q)
    (letI := Fintype.ofFinite T_q.X;
     𝔼 x : T_q.X, Width.ms (fun u_b => T_q.f (y, u_b) x)) ≤
      Real.exp (portion y * A_q + Real.log |(B.coordProd a q y : ℝ)| +
        Width.sphereTerm E + 2 * (G : ℝ) ^ (-2 : ℤ)) ^ 2 := by
  intro init₀ T_q A_q
  let δ : ℝ := (G : ℝ) ^ (-2 : ℤ)
  have hG_real : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  have hδ_pos : 0 < δ := zpow_pos hG_real (-2 : ℤ)
  have hinv_δ : 1 / δ = (G : ℝ) ^ 2 := by
    dsimp only [δ]
    rw [one_div, ← zpow_neg, show -(-2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  let E_max : ℝ := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
    (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
    (Real.exp R_p * basisSumSup E)
  let R₀ : ℝ := Real.exp (portion y * A_q + Width.sphereTerm E + δ)
  let C_prod : ℝ := |(B.coordProd a q y : ℝ)|
  have hC_pos : 0 < C_prod := by
    dsimp only [C_prod]
    rw [abs_pos]
    exact_mod_cast Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.coordProd_natAbs_pos a q y))
  let ds := coordSeq P.jointPasses a q
  let symX : ∀ q', (init₀ q').X → MultiLeafInput r_kit (a₀ q') (b₀ q') := fun _ x => x
  have hpt : ∀ x : (Output.play (init₀ q) ds).X,
      Width.ms (fun u_b => (Output.play (init₀ q) ds).f (y, u_b) x) ≤
        (1 + δ) * (C_prod ^ 2 *
          Width.ms (r_kit.signal y (a₀ q) (b₀ q) (symX q (playProj (init₀ q) ds x) y))) +
        (1 + 1 / δ) * (C_prod * ((G : ℝ) * E_max)) ^ 2 := by
    intro x
    unfold Width.ms
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n_kit))) Finset.univ_nonempty
      ((1 + 1 / δ) * (C_prod * ((G : ℝ) * E_max)) ^ 2),
      Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun u_b _ => ?_
    rw [← Finset.expect_const (s := (Finset.univ : Finset (E →+* ℂ))) Finset.univ_nonempty
      ((1 + 1 / δ) * (C_prod * ((G : ℝ) * E_max)) ^ 2),
      Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun σ _ => ?_
    have haff := play_affine (init₀ q) ds (y, u_b) x
    have hf_init : (init₀ q).f (y, u_b) (playProj (init₀ q) ds x) =
        r_kit.signal y (a₀ q) (b₀ q) (symX q (playProj (init₀ q) ds x) y) u_b := rfl
    rw [hf_init, P.coordSeq_playFactor_eq a q y u_b] at haff
    change ‖σ (((Output.play (init₀ q) ds).f (y, u_b) x : 𝓞 E) : E)‖ ^ 2 ≤ _
    rw [haff]
    push_cast
    have hcast : ((B.coordProd a q y : 𝓞 E) : E) = (B.coordProd a q y : E) := by norm_cast
    rw [map_add, map_mul]
    change ‖σ ((B.coordProd a q y : 𝓞 E) : E) * σ ((r_kit.signal y (a₀ q) (b₀ q) (symX q (playProj (init₀ q) ds x) y) u_b : 𝓞 E) : E) + σ ((playErr (init₀ q) ds (y,u_b) x : 𝓞 E) : E)‖ ^ 2 ≤ _
    rw [hcast, map_intCast]
    refine (norm_add_sq_le_mul _ _ hδ_pos).trans ?_
    rw [norm_mul, Complex.norm_intCast, mul_pow]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (norm_nonneg _)
      (coordSeq_playErr_norm_le P hRp_nn hR_s hR_a (init₀ q) a q y u_b σ x) 2
  let _ : Fintype (Output.play (init₀ q) ds).X := Fintype.ofFinite (Output.play (init₀ q) ds).X
  have hexp_le :
      (letI := Fintype.ofFinite T_q.X;
       𝔼 x : T_q.X, Width.ms (fun u_b => T_q.f (y, u_b) x)) ≤
        (1 + δ) * (C_prod ^ 2 *
          (letI := Fintype.ofFinite (init₀ q).X;
           𝔼 x₀ : (init₀ q).X, Width.ms (r_kit.signal y (a₀ q) (b₀ q) (symX q x₀ y)))) +
        (1 + 1 / δ) * (C_prod * ((G : ℝ) * E_max)) ^ 2 := by
    change (𝔼 x : (Output.play (init₀ q) ds).X,
        Width.ms (fun u_b => (Output.play (init₀ q) ds).f (y, u_b) x)) ≤ _
    refine (Finset.expect_le_expect fun x _ => hpt x).trans ?_
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
      ← Finset.mul_expect, ← Finset.mul_expect]
    have hpj := expect_playProj (init₀ q) ds
      (fun x₀ => Width.ms (r_kit.signal y (a₀ q) (b₀ q) (symX q x₀ y)))
    rw [hpj]
  have hkit_pow :
      (letI := Fintype.ofFinite (init₀ q).X;
       𝔼 x₀ : (init₀ q).X, Width.ms (r_kit.signal y (a₀ q) (b₀ q) (symX q x₀ y))) ≤ R₀ ^ 2 := by
    exact multiLeaf_var_signal_power r_kit a₀ b₀ q y
  have h1 : (1 + δ) * (C_prod ^ 2 *
        (letI := Fintype.ofFinite (init₀ q).X;
         𝔼 x₀ : (init₀ q).X, Width.ms (r_kit.signal y (a₀ q) (b₀ q) (symX q x₀ y)))) ≤
      C_prod ^ 2 * ((1 + δ) * R₀ ^ 2) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hkit_pow (sq_nonneg C_prod)) (by positivity : 0 ≤ 1 + δ)
    linarith only [this]
  have h2 : (1 + 1 / δ) * (C_prod * ((G : ℝ) * E_max)) ^ 2 ≤ C_prod ^ 2 * (δ * R₀ ^ 2) := by
    rw [mul_pow, hinv_δ]
    have hs : (1 + (G : ℝ) ^ 2) * ((G : ℝ) * E_max) ^ 2 ≤ δ * R₀ ^ 2 := herr_small
    calc (1 + (G : ℝ) ^ 2) * (C_prod ^ 2 * ((G : ℝ) * E_max) ^ 2)
        = C_prod ^ 2 * ((1 + (G : ℝ) ^ 2) * ((G : ℝ) * E_max) ^ 2) := by ring
      _ ≤ C_prod ^ 2 * (δ * R₀ ^ 2) := mul_le_mul_of_nonneg_left hs (sq_nonneg C_prod)
  have h3 : 1 + 2 * δ ≤ (Real.exp δ) ^ 2 := by
    have hsq : 1 + 2 * δ ≤ (1 + δ) ^ 2 := by nlinarith [sq_nonneg δ]
    have hex : (1 + δ) ^ 2 ≤ (Real.exp δ) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp δ]) 2
    exact hsq.trans hex
  calc (letI := Fintype.ofFinite T_q.X; 𝔼 x : T_q.X, Width.ms (fun u_b => T_q.f (y, u_b) x))
      ≤ C_prod ^ 2 * ((1 + δ) * R₀ ^ 2) + C_prod ^ 2 * (δ * R₀ ^ 2) :=
        hexp_le.trans (add_le_add h1 h2)
    _ = C_prod ^ 2 * (1 + 2 * δ) * R₀ ^ 2 := by ring
    _ ≤ C_prod ^ 2 * (Real.exp δ) ^ 2 * R₀ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (sq_nonneg C_prod)) (sq_nonneg R₀)
    _ = (C_prod * Real.exp δ * R₀) ^ 2 := by ring
    _ = Real.exp (portion y * A_q + Real.log C_prod + Width.sphereTerm E + 2 * δ) ^ 2 := by
        congr 1
        dsimp only [R₀]
        rw [← Real.exp_log hC_pos, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
        congr 1
        ring

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.expect_playProj
#print axioms Erdos137.FinalSheetAssembly.play_blocks_playErr_norm_le
#print axioms Erdos137.FinalSheetAssembly.coordSeq_playErr_norm_le
#print axioms Erdos137.FinalSheetAssembly.norm_add_sq_le_mul
#print axioms Erdos137.FinalSheetAssembly.coordTape_ms_expect_le
