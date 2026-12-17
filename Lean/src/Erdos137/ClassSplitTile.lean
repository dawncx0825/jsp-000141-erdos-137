import Erdos137.ClassPlan
import Erdos137.ClassSplit
import Erdos137.ClassPellEnd

namespace Erdos137

/-- The prime-cube part of one fixed coefficient row. -/
def CubePart (A R mask P : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ P →
    ∀ x : ℕ, 1 ≤ x → x ≤ R → mask.testBit (x%6) = true →
      p^3 ∣ A*x^2+1 → RowResult (A*x^2)

/-- The four needed equations must all occur in the checked Pell table.
Only the statement fields, not the witness lists, are compared. -/
def pellPresent (A R mask : ℕ) : Bool :=
  [1,2,3,6].all (fun d => pellRows.any (fun r =>
    r.A == A && r.R == R && r.mask == mask && r.d == d))

private theorem inFour (d : ℕ) (hd : d ∣ 6) : d ∈ ([1,2,3,6] : List ℕ) := by
  have hl := Nat.pos_of_dvd_of_pos hd (by decide)
  have hu := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases d <;> first | decide | exact (show ¬4 ∣ 6 by decide) hd |>.elim |
    exact (show ¬5 ∣ 6 by decide) hd |>.elim

theorem splitRow (A R mask P : ℕ) (hbound : A*R^2+1 < (P+1)^3)
    (hpell : pellPresent A R mask = true) (cube : CubePart A R mask P)
    (x : ℕ) (hx : 1 ≤ x) (hu : x ≤ R) (hm : mask.testBit (x%6) = true) :
    RowResult (A*x^2) := by
  intro hn hminus hplus
  rcases classSplit A x hplus with ⟨d,y,hd,hy,he⟩ | ⟨p,hp,h5,hdiv⟩
  · unfold pellPresent at hpell
    have hit := List.all_eq_true.mp hpell d (inFour d hd)
    obtain ⟨r,hr,matchRow⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true, beq_iff_eq] at matchRow
    obtain ⟨⟨⟨hA,hR⟩,hmask⟩,hd'⟩ := matchRow
    have hallowed := pellRowAllowed r hr x y hx (by rwa [hR]) hy
      (by rwa [hd',hA]) (by rwa [hmask])
    rw [← hA] at hminus ⊢
    exact pellRowMinus r hr x hallowed hminus
  · have hle : p ≤ P := by
      have hl := Nat.le_of_dvd (Nat.succ_pos _) hdiv
      have hr := Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hu 2)) 1
      by_contra! hgt
      exact not_le_of_gt hbound ((Nat.pow_le_pow_left (show P+1 ≤ p from hgt) 3).trans
        (hl.trans hr))
    exact cube p hp h5 hle x hx hu hm hdiv hn hminus hplus

theorem splitTile (c mask : ℕ) (b : Tile) (h1 : b.hi = b.lo+1)
    (h2 : c*(unit6 b.lo)^3*b.R^2+1 < (b.P+1)^3)
    (hpell : pellPresent (c*(unit6 b.lo)^3) b.R mask = true)
    (cube : CubePart (c*(unit6 b.lo)^3) b.R mask b.P) : b.Done c mask := by
  intro u x hl hu hx hx' hm
  rw [show u = b.lo by omega]
  exact splitRow _ _ _ _ h2 hpell cube x hx hx' hm

def Tile.splitOK (c mask : ℕ) (b : Tile) : Bool :=
  decide (b.hi = b.lo+1 ∧ c*(unit6 b.lo)^3*b.R^2+1 < (b.P+1)^3) &&
    pellPresent (c*(unit6 b.lo)^3) b.R mask

theorem splitTileOfOK (c mask : ℕ) (b : Tile) (h : b.splitOK c mask = true)
    (cube : CubePart (c*(unit6 b.lo)^3) b.R mask b.P) : b.Done c mask := by
  simp only [Tile.splitOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact splitTile c mask b h.1.1 h.1.2 h.2 cube

end Erdos137
