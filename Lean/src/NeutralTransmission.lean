/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/NeutralSubstitution/Transmission.lean,
Apache License 2.0. Adapted to quadratic flags and relative denominator primes.
-/
import NeutralStar
import NeutralRows
import OAI.NumberTheory.Beal.WindowPrice.LocalLaws
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Erdos364.Relative.Neutral
open OAI.NumberTheory.Beal

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile
open NeutralSubstitution (Signals denominators cooling cooling_pos
  RealizesRow realizesProfile_of_basis)
open scoped Classical

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input R K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

def signal (x : W.Val (fun _ => X)) (j : J) (k : Fin 2) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Signals.taps, Test.read_sum, World.sees_finset_sup, Test.read_tap, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp only [Signals.taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : Flag R) :
    W.Sees ((flagTaps Y F).read L) x ↔
      ∀ j (i : Fin 2), W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun n ω => ∑ k, F.coeff K i k * signal Y x j k n ω) := by
  simp only [flagTaps, Test.read_sum, World.sees_finset_sup, Test.read_tap,
    Tap.sees_read, ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (auxWin Y a hd i k j σ)
      ((a.D σ i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D σ i).scale κ hk) (t j) (a.χ σ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((star Y a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D σ i).scale κ hk) (Y.t j) (a.χ σ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) :=
  sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((star Y a hd hk).read L) x)
    (i : Fin m) (j : J) (σ : Gal(K/ℚ)) (k : Fin 2) :
    L.RealizesProfile W Y.cut (((a.D σ i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ σ i) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k

variable [Profiles] (P : System K) (T : Test K A)

lemma discount (hT : T.Pure) :
    P.C.cost ((T + star Y a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, star_discount]
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + star Y a hd hk) ≤ (P.W v κ).cost (T + flagTaps Y (s.flag v)) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    of_flag hk σ ((sees_flag Y hx.assigns _).mp hx j) (((a.admits σ i k).fin v).flag hv)

lemma plain (hv : v ∉ S) (hi : ∀ σ i, v.resPrime ∉ denominators s.window (a.D σ i)) :
    (P.W v κ).cost (T + star Y a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) (.inr (((a.admits σ i k).fin v).integral hv (fun h => hi σ i (Finset.mem_filter.mp h).1)))

lemma cooled [IsGalois ℚ K] [JetAPI K]
    (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ σ i, v.resPrime ∈ denominators s.window (a.D σ i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.window δ v.resPrime) :
    (P.W v κ).cost (T + star Y a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + star Y a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps 0).scale r).Pure := by
    rw [Test.Pure, Test.all_scale, Test.all_add]
    exact ⟨hT, (Y.only_taps 0).pure⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add, Test.read_add, World.sees_sup] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [star, map_sum, Test.win, Test.scale_run]
  refine (sees_aux Y a hd hk hx.assigns (fun j => r * Y.t j)).mpr fun i k j σ => ?_
  have hy := (sees_taps_scale Y hx.assigns r).mp h₂ j
  have hfin := (a.admits σ i k).fin v
  by_cases hi : v.resPrime ∈ dens (s.classFor σ) s.window (a.D σ i)
  · obtain ⟨⟨hu, hsupp⟩, he⟩ := hs σ i (Finset.mem_filter.mp hi).1
    exact of_loose hk hu (Finset.mem_filter.mp hi).1 hδ (ht j) he σ (Finset.mem_filter.mp hi).2 hy
      (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) (hfin.loose hv)
  exact RealizesRow.of_taps σ hy (.inr (hfin.integral hv hi))

end Erdos364.Relative.Neutral

