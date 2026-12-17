import UpJetGridSchedule
import UpChebRealPeriod

namespace Erdos137.Calibration.Edge
open Finset Real Erdos137.PrimeSplit OAI.NumberTheory.Beal
open Filter NumberField Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section
variable {G M F k : ℕ} {t : ℝ}

theorem table_fits (hG : 2 ≤ G) (hF : F ≤ G^2) :
    G*(G^2+F) ≤ G^4 := by
  calc
    G*(G^2+F) ≤ G*(G^2+G^2) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) hF)
    _ = 2*G^3 := by ring
    _ ≤ G*G^3 := Nat.mul_le_mul_right _ hG
    _ = G^4 := by ring

theorem grid_room (hG : 4 ≤ G) (hMF : G*(M+F) ≤ G^4) :
    (G:ℝ)*((M+F:ℕ):ℝ)*2*(G/2+2) ≤ (G:ℝ)^6 := by
  have hc : (G:ℝ)*((M+F:ℕ):ℝ) ≤ (G:ℝ)^4 := by exact_mod_cast hMF
  have hg : 4 ≤ (G:ℝ) := by exact_mod_cast hG
  have hl : 2*((G:ℝ)/2+2) ≤ (G:ℝ)^2 := by nlinarith
  rw [mul_assoc]
  exact (mul_le_mul hc hl (by positivity) (by positivity)).trans_eq (by ring)

theorem slot_gap {d : ℝ} (hd : 4*(G:ℝ) ≤ d)
    {x : ℕ → ℝ} (hg : ∀ i j : ℕ, i < j → x i + ((j:ℝ)-i)*d ≤ x j)
    {i j : ℕ} (h : i < j) {a b : ℝ}
    (ha : |a-x i| ≤ (G:ℝ)/2) (hb : |b-x j| ≤ (G:ℝ)/2) :
    a + 3*(G:ℝ) ≤ b := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have hstep : 4*(G:ℝ) ≤ ((j:ℝ)-i)*d :=
    hd.trans (le_mul_of_one_le_left (le_trans (by positivity) hd) (by linarith only [hi]))
  linarith only [hstep,hg i j h,(abs_le.mp ha).2,(abs_le.mp hb).1]

set_option maxHeartbeats 1200000 in
theorem height_grid (K : Type) [Field K] [NumberField K] (k : ℕ) (ht : 1 < t) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), 0 < C₀ ∧
    ∀ᶠ G : ℕ in atTop, ∀ p₀ : Nat.Primes, ∃ p : Option (Fin k) → Nat.Primes,
      (∀ i, p i ≠ p₀ ∧ Eligible K C₀ (p i) ∧
        periodTarget G i < log (p i).val ∧ log (p i).val < periodTarget G i + 1) ∧
      CanPlace univ p ((eps G)^2) (exp ((b₀:ℝ)*(log G)^2)) ∧
      ∀ (M F : ℕ) [NeZero M], G*(M+F) ≤ G^4 →
      ∀ d : ℝ, 4*(G:ℝ) ≤ d →
      ∀ r : Fin G → Fin F → ℝ, (∀ j i, 0 < r j i ∧ r j i ≤ (G:ℝ)/2) →
      ∀ (b : Fin G → Fin M → Fin k → ℝ) (a : Fin G → Fin F → Fin k → ℝ),
      ∃ (x : ℕ → ℝ) (s : Fin (G*(M+F)) → ℕ),
        (∀ j : ℕ, (j+1:ℝ)*d ≤ x j ∧ x j ≤ (j+1:ℝ)*(d+exp ((b₀:ℝ)*(log G)^2))) ∧
        (∀ i j : ℕ, i < j → x i + ((j:ℝ)-i)*d ≤ x j) ∧
        (∀ i j : ℕ, i < j → ∀ z y : ℝ, |z-x i| ≤ (G:ℝ)/2 → |y-x j| ≤ (G:ℝ)/2 →
          z+3*(G:ℝ) ≤ y) ∧
        (∀ j i l, Hits (log (p (some l)).val) (eps G/10)
          (x (candidate G M F (j,i)) - b j i l)) ∧
        (∀ j i l, Hits (log (p (some l)).val) (eps G/10)
          (x (filler G M F (j,i)) - a j i l)) ∧
        ∀ c : ℝ, ∃ (J : Grid G (Fin M) t) (C : Fin (G*(M+F)) → Band),
          J.U = univ ∧ J.shift = s ∘ candidate G M F ∧ J.band = C ∘ candidate G M F ∧
          J.cover.hi = (p none).val * J.cover.lo ∧ (∀ i, C i ≤ J.cover) ∧
          (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) ∧
          (∀ i, (C i).len = table (fun _ (_ : Fin M) => log t) r i) ∧
          (∀ i, ((p none).val:ℝ)^(s i)*(C i).lo = exp (c+x i)) ∧
          (∀ j i, ((p none).val:ℝ)^(s (filler G M F (j,i)))*(C (filler G M F (j,i))).hi =
            exp (c+x (filler G M F (j,i))+r j i)) ∧
          (∀ u, ((p none).val:ℝ)^(J.shift u)*(J.band u).lo =
            exp (c+x (candidate G M F u))) := by
  obtain ⟨C,b₀,hC,h⟩ := periods K k
  refine ⟨C,b₀,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*log t)),eps_zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num))] with G hp hG hw hδ p₀
  obtain ⟨p,hp,h⟩ := hp p₀
  refine ⟨p,hp,h,?_⟩
  intro M F _ hMF d hd r hr b a
  change eps G < 1/10 at hδ
  change 2*log t ≤ (G:ℝ) at hw
  have hroom := (grid_room hG hMF).trans (hp none).2.2.1.le
  have : NeZero G := ⟨by omega⟩
  obtain ⟨x,s,hx,hg,hb,ha,hc⟩ := ordered_grid (d:=d) h (by nlinarith [eps_pos G])
    ht (show log t ≤ (G:ℝ)/2 by linarith) hroom r hr b a
  have inc {R z : ℝ} (h : Hits R ((eps G)^2) z) : Hits R (eps G/10) z := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,hj.trans (by nlinarith [eps_pos G])⟩
  exact ⟨x,s,hx,hg,fun _ _ hij _ _ hz hy => slot_gap hd hg hij hz hy,
    fun j i l => inc (hb j i l),fun j i l => inc (ha j i l),hc⟩

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.height_grid
