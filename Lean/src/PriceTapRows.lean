import PriceReload
import PriceSpan

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {ι : Type} {u : Ultrafilter ι} {L : Series u}
  (I : Sector) {β : Type} [Fintype β] (n m : ℕ)

theorem insertZero_mul (z : 𝓞 K) (x : ModO K m) :
    insertZero n m (modO m z * x) = modO (n*m) z * insertZero n m x := by
  obtain ⟨y,rfl⟩ := modO_surjective x
  rw [← map_mul,insertZero_modO,insertZero_modO,← map_mul,mul_left_comm (n:𝓞 K)]

def modForm (m : ℕ) (c : β → 𝓞 K) : Form (ModO K m) β where
  toFun y := ∑ i, modO m (c i)*y i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem modForm_shiftIn (c : β → 𝓞 K) (i : ι) (x : β → ModO K m) :
    modForm (n*m) c (shiftIn n m i x) = insertZero n m (modForm m c x) := by
  change (∑ j, modO _ (c j)*insertZero n m (x j)) =
    insertZero n m (∑ j,modO _ (c j)*x j)
  rw [map_sum]
  exact sum_congr rfl fun j _ => (insertZero_mul n m (c j) (x j)).symm

variable [NumberField K] [NeZero n] [NeZero m] {α : Type}

def tapRows (m : ℕ) [NeZero m] (S : Finset α) (C : α → β → 𝓞 K) (d : α → ℝ) :
    BProbe L I (fun _ => β → ModO K m) :=
  S.sup fun i => (tap (d i) : BProbe L I (fun _ => ModO K m)).pull
    (fun _ => (modForm m (C i)).toAddMonoidHom)

theorem tapRows_ceil (S : Finset α) (C : α → β → 𝓞 K) (d : α → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ H) :
    (tapRows (L:=L) I m S C d).Ceil H :=
  ceil_finset_sup hH fun i hi =>
    ((ceil_tap (hd i hi).1).pull (hd i hi).1 _).mono (hd i hi).2

theorem tapRows_shiftIn (S : Finset α) (C : α → β → 𝓞 K) (d : α → ℝ)
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    (tapRows (L:=L) I (n*m) S C d).pull (shiftIn n m) = tapRows I m S C d := by
  rw [tapRows,pull_finset_sup,tapRows]
  refine Finset.sup_congr rfl fun i hi => ?_
  let Q := (tap (d i) : BProbe L I (fun _ => ModO K (n*m)))
  have h : Q.pull (fun _ => insertZero n m) = tap (d i) :=
    tap_pull_inj _ (hd i hi) (fun _ => insertZero_inj n m)
  rw [← h,pull_pull,pull_pull]
  exact pull_congr _ (.of_forall (modForm_shiftIn n m (C i)))

end
end Erdos137.Price
#print axioms Erdos137.Price.tapRows_shiftIn
