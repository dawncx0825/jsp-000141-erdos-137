import PriceCutFinal
import PriceTapSpan

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} (I : Sector)
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p}
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  (A : BProbe L I (fun _ => β → b.alphabet K))
  (r : α → Form (b.alphabet K) β) (Y : α → β → 𝓞 K) (B : γ → β → 𝓞 K)
  (c : α → 𝓞 K) (a : γ → 𝓞 K)

theorem mix_mod :
    mixO (b:=b) (fun i => modForm _ (Y i)) c = modForm _ (fun j => ∑ i, c i * Y i j) := by
  apply LinearMap.ext
  intro t
  simp only [mixO,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change (∑ i, modO _ (c i) * ∑ j, modO _ (Y i j) * t j) =
      ∑ j, modO _ (∑ i, c i * Y i j) * t j
  simp only [map_sum,map_mul,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem residual_read {v : ℝ} (hv : 0 ≤ v)
    (hY : ∀ i, readsAt I A v (r i - modForm _ (Y i)))
    (hB : ∀ i, a i ≠ 0 → readsAt I A v (modForm _ (B i)))
    (z : 𝓞 K) (Z : β → 𝓞 K)
    (he : ∀ j, ∑ i, c i * Y i j = z * Z j + ∑ i, a i * B i j) :
    ∃ W : Form (b.alphabet K) β, readsAt I A v W ∧
      ∀ t, mixO r c t = modO _ z * modForm _ Z t + W t := by
  let D := fun i => r i - modForm _ (Y i)
  let H := knownForms I (tap v) A (reads_stable I hv)
  have h₁ : mixO D c ∈ H := reads_sum I A hv D (fun i => modO _ (c i)) (fun i _ => hY i)
  have h₂ : mixO (b:=b) (fun i => modForm _ (B i)) a ∈ H :=
    reads_sum I A hv _ (fun i => modO _ (a i)) (fun i h => hB i (fun h' => h (by rw [h',map_zero])))
  refine ⟨_,H.add_mem h₁ h₂,fun t => ?_⟩
  have hD : mixO D c = mixO r c - mixO (b:=b) (fun i => modForm _ (Y i)) c := by
    simp only [D,mixO,smul_sub,sum_sub_distrib]
  rw [hD,mix_mod,mix_mod]
  simp only [LinearMap.add_apply,LinearMap.sub_apply]
  have hZ : modForm (p.val^b.n) (fun j => ∑ i, c i * Y i j) t =
      modO _ z * modForm _ Z t + modForm _ (fun j => ∑ i, a i * B i j) t := by
    simp only [modForm,LinearMap.coe_mk,AddHom.coe_mk,he,map_add,map_mul,add_mul,
      sum_add_distrib,mul_sum,mul_assoc]
  rw [hZ]
  abel

end
end Erdos137.Price
#print axioms Erdos137.Price.residual_read
