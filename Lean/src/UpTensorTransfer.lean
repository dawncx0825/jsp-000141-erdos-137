import UpTensorNominal
import OAI.NumberTheory.Beal.WindowPrice.Price
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators Topology
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
   [Profiles] (P : WindowPrice.System K) (v : FinPlace K)

theorem melt (S T : Test K A) (hs : S.Pure) (ht : T.Pure) {b : ℝ}
    (h : ∀ κ > 0, ∀ L : ScaledModel v κ,
      (T.read L).cost - (S.read L).cost ≤ Asymptotic.const L.U b) :
    P.C.cost T - P.C.cost S ≤ b := by
  have h₁ (κ : ℝ) (hk : 0 < κ) : (P.W v κ).cost T - (P.W v κ).cost S ≤ b := by
    transfer_price P.W_transfer v hk
    intro L
    rw [← Asymptotic.const_le (u:=L.U),map_sub,L.const_testPrice,L.const_testPrice]
    exact h κ hk L
  have h₂ := (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))
    (a:=0))).mul_const (T.fee / v.place.weight)
  rw [zero_mul] at h₂
  have h₃ : Tendsto (fun κ : ℝ => b + κ*(T.fee / v.place.weight)) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero,id_eq] using h₂.const_add b
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h₃
  filter_upwards [self_mem_nhdsWithin] with κ hk
  change 0 < κ at hk
  linarith only [P.pf_single v hk ht, P.dom v hk hs, h₁ κ hk]

variable {J : Type} [Fintype J] [Nonempty J]

theorem world_sweep (T : (J → ℝ) → Test K A) (d H p : J → ℝ) (r b R ε : ℝ)
    (hε : 0 ≤ ε) (hr : 0 < r) (hd : (T d).Pure) (hH : (T H).Pure)
    (hw : ∀ κ > 0, ∀ L : ScaledModel v κ, ((T H).read L).cost - ((T d).read L).cost ≤
      Asymptotic.const L.U (r * (𝔼 i, (H i - d i) * (p i + R)))) :
    sweep p (fun a => P.C.cost (T a) / r - b) R ε d H := by
  have hu := melt P v (T d) (T H) hd hH hw
  unfold sweep
  rw [sub_sub_sub_cancel_right,← sub_div]
  apply le_trans _ (le_add_of_nonneg_right hε)
  exact (div_le_iff₀' hr).mpr hu

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.world_sweep

