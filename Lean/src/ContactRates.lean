import ContactTurns
import ContactLocal

namespace Erdos137.Relative
open Real MeasureTheory Set Finset Scalar
open scoped Interval
noncomputable section

def firstRate (n : ℕ) (d δ u x : ℝ) := index n * (d * firstValue u x + δ/2)
def bothRate (n : ℕ) (d δ u b x : ℝ) := index n * (d * secondValue u b x + 4*δ/2)

def foldedRate (n : ℕ) (d δ p : ℝ) (u b : ℕ → ℝ) (w : ℝ) :=
  ∑ s ∈ Finset.range 4, stripIntegral p s
    (fun t => firstRate n d δ (u s) (w/t)) (fun t => bothRate n d δ (u s) (b s) (w/t))

private theorem strip_rate (n : ℕ) (d δ : ℝ) {p : ℝ} (hp : 2 ≤ p)
    (s : ℕ) (u b w : ℝ) :
    stripIntegral p s (fun t => firstRate n d δ u (w/t))
        (fun t => bothRate n d δ u b (w/t)) =
      index n * d * stripIntegral p s (fun t => firstValue u (w/t))
        (fun t => secondValue u b (w/t)) +
      index n * (δ/2) * stripIntegral p s (fun _ => 1) (fun _ => 4) := by
  let g (t : ℝ) := firstValue u (w/t)
  let h (t : ℝ) := secondValue u b (w/t)
  let G (t : ℝ) := mixedRate g h (t/p^s)
  let H (t : ℝ) := mixedRate (fun _ => 1) (fun _ => 4) (t/p^s)
  have cont {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
      ContinuousOn (fun t => w/t) [[a,z]] :=
    continuousOn_const.div continuousOn_id
      (fun _ ht => ne_of_mem_of_not_mem ht (notMem_uIcc_of_lt ha hz))
  have hps := (pow_pos (by linarith : 0 < p) s).ne'
  have hi : Integrable G := (mixedRate_int (g:=g) (h:=h)
    ((firstValue_cont _).comp_continuousOn (cont (by norm_num) (by norm_num))).intervalIntegrable
    ((secondValue_cont _ _).comp_continuousOn
      (cont (by norm_num) (by norm_num))).intervalIntegrable).comp_div hps
  have hj : Integrable H := (mixedRate_int (g:=fun _ => 1) (h:=fun _ => 4)
    intervalIntegrable_const intervalIntegrable_const).comp_div hps
  have he : (fun t : ℝ => mixedRate (fun v => firstRate n d δ u (w/v))
      (fun v => bothRate n d δ u b (w/v)) (t/p^s)) =
      fun t => index n * d * G t + index n * (δ/2) * H t := by
    ext t
    simp only [firstRate,bothRate,G,H,g,h,mixedRate,indicator]
    split_ifs <;> ring
  unfold stripIntegral
  rw [he,intervalIntegral.integral_add (hi.const_mul _).intervalIntegrable
    (hj.const_mul _).intervalIntegrable,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold G H g h
  ring

theorem foldedRate_eq (n : ℕ) (d δ : ℝ) {p : ℝ} (hp : 2 ≤ p)
    (u b : ℕ → ℝ) (w : ℝ) :
    foldedRate n d δ p u b w =
    index n * (d * foldedVolume p u b w + δ/2 * (∫ t : ℝ, Mixed.profile t ^ 2)) := by
  unfold foldedRate foldedVolume
  simp_rw [strip_rate n d δ hp]
  rw [sum_add_distrib,← mul_sum,← mul_sum,stripIntegral_sum hp (g:=fun _ => 1)
    (h:=fun _ => 4) intervalIntegrable_const intervalIntegrable_const,Mixed.orderSquare_eq]
  simp only [intervalIntegral.integral_const,smul_eq_mul,Mixed.orderSquare]
  ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.foldedRate_eq
