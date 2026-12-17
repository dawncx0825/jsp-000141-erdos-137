import UpPolarSweep
import UpTensorTransfer
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators Topology
noncomputable section
variable {K X Y σ : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
   [Profiles] (P : WindowPrice.System K) (v : FinPlace K)


theorem pure_cooling {T : Test K A} (ht : T.Pure) :
    Tendsto (fun κ => (P.W v κ).cost T) (𝓝[>] 0) (𝓝 (P.C.cost T)) := by
  have h₀ := (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))
    (a:=0))).mul_const (T.fee / v.place.weight)
  rw [zero_mul] at h₀
  have h₁ : Tendsto (fun κ : ℝ => P.C.cost T - κ*(T.fee / v.place.weight)) (𝓝[>] 0)
      (𝓝 (P.C.cost T)) := by simpa only [sub_zero,id_eq] using h₀.const_sub (P.C.cost T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hk
    exact sub_le_comm.mp (P.pf_single v hk ht)
  filter_upwards [self_mem_nhdsWithin] with κ hk
  exact P.dom v hk ht

variable [Fintype σ] [Nonempty σ]
  (F R : σ → Test K (A.prod B)) (D : σ → Test K A) (V H : Test K B)
  (b : ℝ)

theorem average_cooling (hf : ∀ i, (F i).Pure) (hr : ∀ i, (R i).Pure)
    (hd : ∀ i, (D i).Pure) (hv : V.Pure) (hh : H.Pure)
    (hw : ∀ κ > 0, ∀ L : ScaledModel v κ,
      (H.read L).cost - (V.read L).cost ≤ Asymptotic.const L.U b +
        ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ •
          ((1/2 : ℝ) • ((F i).read L).cost + (1/2 : ℝ) • ((R i).read L).cost -
            ((D i).read L).cost - (V.read L).cost)) :
    P.C.cost H - P.C.cost V ≤ b +
      ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ *
        (1/2 * P.C.cost (F i) + 1/2 * P.C.cost (R i) - P.C.cost (D i) - P.C.cost V) := by
  let hc (T : TestPrice K) := b +
    ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ *
     (1/2*T.cost (F i) + 1/2*T.cost (R i) - T.cost (D i) - T.cost V)
  have ht : Tendsto (fun κ => hc (P.W v κ)) (𝓝[>] 0) (𝓝 (hc P.C)) := by
    apply Tendsto.const_add
    apply tendsto_finset_sum
    intro i _
    exact (((((pure_cooling P v (hf i)).const_mul (1/2)).add
      ((pure_cooling P v (hr i)).const_mul (1/2))).sub
      (pure_cooling P v (hd i))).sub (pure_cooling P v hv)).const_mul _
  apply le_of_tendsto_of_tendsto ((pure_cooling P v hh).sub (pure_cooling P v hv)) ht
  filter_upwards [self_mem_nhdsWithin] with κ hk
  change 0 < κ at hk
  change (P.W v κ).cost H - (P.W v κ).cost V ≤ hc (P.W v κ)
  unfold hc
  transfer_price P.W_transfer v hk
  intro L
  rw [← Asymptotic.const_le (u:=L.U)]
  simp only [map_sub,map_add,map_sum,← smul_eq_mul,map_smul,L.const_testPrice]
  exact hw κ hk L

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pure_cooling
#print axioms Erdos137.Calibration.average_cooling
