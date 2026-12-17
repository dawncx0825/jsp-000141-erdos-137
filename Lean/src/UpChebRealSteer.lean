import UpChebRealResonance
import UpChebRealPhase

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] [NumberField K] {S : Finset I}
  {p : I → Nat.Primes} {T A B : ℝ}

theorem steer {i : I} (hi : i ∉ S) (hT : 4 ≤ T) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (h : CanPlace S p (1/(T^13*A^4)) B)
    {C : ℝ} {p₀ : Nat.Primes} {u D : ℝ} {P : Finset Nat.Primes}
    (hu : 1 ≤ u) (hu' : u+1 ≤ T) (hD : 0 < D) (hd : D ≤ T)
    (hbig : T^8*A^2*B ≤ exp u) (hp : Pool K C u p₀ P)
    (hsize : 8*exp u ≤ D*u*P.card) :
    ∃ q ∈ P, CanPlace (insert i S) (Function.update p i q)
      (1/A) (T^13*A^3*B) := by
  have hT' : 0 < T := by linarith
  have hA' : 0 < A := by linarith
  have hB' : 0 < B := by linarith
  have hu₀ : 0 < u := by linarith
  let n := ⌈T*A⌉₊
  let δ := 1 / (T^10*A^2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hA)) |>.trans
      (by norm_num)
  have hn : 1 ≤ n := Nat.ceil_pos.mpr (by positivity)
  have hnl : T*A ≤ (n:ℝ) := Nat.le_ceil _
  have hnu : (n:ℝ) ≤ T^2*A := by
    have hta : 1 ≤ T*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    unfold n
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T*A by positivity)]
  obtain ⟨r,hr,hr',hz⟩ := h.next (fun _ => 0) 1
  simp only [sub_zero] at hz
  have hsp : 6*(n:ℝ)^2*r ≤ P.card := by
    apply le_of_mul_le_mul_left _ (show 0 < D*u by positivity)
    refine le_trans ?_ hsize
    calc
      _ ≤ T*T*(6*(T^2*A)^2*(2*B)) := by gcongr <;> linarith
      _ = 12*(T^6*A^2*B) := by ring
      _ ≤ 8*T^2*(T^6*A^2*B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = 8*(T^8*A^2*B) := by ring
      _ ≤ 8*exp u := by gcongr
  have hde : 24*exp u*(n:ℝ)^2*δ*(u+1)^2 < P.card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ D*u by positivity)
    refine lt_of_lt_of_le ?_ hsize
    calc
      _ ≤ T*T*(24*exp u*(T^2*A)^2*δ*T^2) := by gcongr; linarith
      _ = 24/T^2 *exp u := by unfold δ; field_simp
      _ < 8*exp u := by
        apply mul_lt_mul_of_pos_right _ (exp_pos _)
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨q,hq,ha⟩ := avoid_resonance hu hr hδ' n hn
    (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1⟩) hsp hde
  have hm : (n:ℝ)/δ ≤ T^12*A^3 := by
    unfold δ
    rw [one_div,div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hnu (by positivity)).trans_eq (by ring)
  have hl : 1 ≤ T^12*A^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hA)
  refine ⟨q,hq,h.insert (by positivity) hi hr hr' hz q n hn hδ ha ?_ ?_ ?_⟩
  · obtain ⟨_,hh⟩ := log_range (hp q hq).1 (hp q hq).2.1
    rw [div_le_div_iff₀ (by positivity) hA']
    linarith [mul_le_mul_of_nonneg_right (hh.le.trans hu') hA'.le]
  · have hx : 1+(n:ℝ)/δ ≤ T*(T^12*A^3) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by field_simp)
  · have hx : B + n/δ*(1+B) ≤ 3*B*(T^12*A^3) := by
      linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 1+B by linarith),
        mul_le_mul_of_nonneg_left hB (show 0 ≤ T^12*A^3 by positivity),
        mul_le_mul_of_nonneg_left hl hB'.le]
    refine hx.trans ?_
    linarith [mul_le_mul_of_nonneg_right (show 3 ≤ T by linarith) (show 0 ≤ B*(T^12*A^3) by positivity)]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.steer
