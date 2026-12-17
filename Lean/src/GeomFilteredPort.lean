import GeomPorts
import GeomWeightFrame

/- One packet consists only of the paths with a designated marker
   and sector. Restrict the clock to precisely those paths. The two
   support comparisons are respectively at the current low endpoint
   and the preceding high endpoint. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Cascade.Async
open scoped Classical BigOperators
variable {D I : Type} [Fintype D] [DecidableEq D] (c : I ↪ D) {n q : ℕ}

abbrev Selected (n : ℕ) := {p : Path D n // p.1 ∈ Set.range c}
abbrev beginAt (p : Selected c n) := start p.val
abbrev Live (n q : ℕ) := Moving (beginAt c (n := n)) (n+2) q

def forget (n q : ℕ) : Live c n q ↪ Clock.Port D n q where
  toFun p := ⟨(p.val.1.val,p.val.2),p.property⟩
  inj' _ _ h := Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.val.1) h))
    (congrArg (fun p => p.val.2) h))

def first (n q : ℕ) : (↥(slice D n q) × I) ↪ Live c n q where
  toFun x := ⟨(⟨rows c n q x,⟨x.2,rfl⟩⟩,(x.1.val (c x.2)).castSucc),
    (enter c n q x).property⟩
  inj' _ _ h := (enter c n q).injective (congrArg (forget c n q) h)

def second (n q : ℕ) : (↥(slice D n q) × I) ↪ Live c n (q+1) where
  toFun x := ⟨(⟨rows c n q x,⟨x.2,rfl⟩⟩,(x.1.val (c x.2)).succ),
    (leave c n q x).property⟩
  inj' _ _ h := (leave c n q).injective (congrArg (forget c n (q+1)) h)

theorem first_iff (p : Live c n q) : p ∈ Set.range (first c n q) ↔ p.val.2.val ≤ n := by
  constructor
  · rintro ⟨x,rfl⟩
    exact Nat.le_of_lt_succ (x.1.val (c x.2)).isLt
  · intro h
    obtain ⟨x,hx⟩ := (enter_iff c (forget c n q p)).mpr ⟨p.val.1.property,h⟩
    exact ⟨x,(forget c n q).injective hx⟩

theorem second_iff (p : Live c n (q+1)) :
    p ∈ Set.range (second c n q) ↔ 0 < p.val.2.val := by
  constructor
  · rintro ⟨x,rfl⟩
    exact Nat.succ_pos _
  · intro h
    obtain ⟨x,hx⟩ := (leave_iff c (forget c n (q+1) p)).mpr ⟨p.val.1.property,h⟩
    exact ⟨x,(forget c n (q+1)).injective hx⟩

theorem final_time (p : Selected c n) : beginAt c p + (n+2) ≤ last D n + 2 := by
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (end_le p.val) 2

variable {K X : Type} [Field K] {A : Env X} (P : Mux K A Unit D 1) (g : Factor)

def ν (p : Live c n q) := (bandAt ((P.grid g n).base p.val.1.val) p.val.2.val).lo

theorem band_eq (p : Path D n) (j : Fin (n+1)) :
    bandAt ((P.grid g n).base p) j.val = (P.stretch (P.factor g (page p j))).base p.1 := by
  ext <;> simp [bandAt,grid,stretch,page,line_val _ _ _ _ j,mul_assoc]

theorem first_freq (s : ↥(slice D n q)) (i : I) :
    ν c P g (first c n q (s,i)) = (P.factor g s.val).val⁻¹ * (P.base (c i)).lo := by
  change (bandAt ((P.grid g n).base (path (c i) s.val)) (s.val (c i)).val).lo = _
  rw [band_eq P g (path (c i) s.val) (s.val (c i)),page_path]
  rfl

theorem second_freq (s : ↥(slice D n q)) (i : I) :
    ν c P g (second c n q (s,i)) = (P.factor g s.val).val⁻¹ * (P.base (c i)).hi := by
  change (bandAt ((P.grid g n).base (path (c i) s.val)) ((s.val (c i)).val+1)).lo = _
  rw [lo_succ,band_eq P g (path (c i) s.val) (s.val (c i)),page_path]
  rfl

def timeOffset (D : Type) [Fintype D] (n q : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)+1+(Fintype.card D:ℝ)*(n+1:ℕ)-q

theorem clock_eq (p : Live c n q) :
    (P.grid g n).start p.val.1.val - (p.val.2.val:ℝ) = timeOffset D n q := by
  change gridOffset (page p.val.1.val 0) - (p.val.2.val:ℝ) = _
  have he : level (page p.val.1.val 0) + p.val.2.val = q := p.property
  rw [offset,timeOffset,← sub_add_eq_sub_sub,← Nat.cast_add,he]

theorem pre (p : Live c n q) (T : ℝ) :
    Prelude.top (P.grid g n) T p.val.1.val (p.val.2.val+1) =
      (timeOffset D n q + 1)*T := by
  rw [Prelude.top,← clock_eq c P g p]
  ring

theorem post (p : Live c n q) (T : ℝ) :
    Prelude.top (P.grid g n) T p.val.1.val (p.val.2.val+1+1) =
      timeOffset D n q*T := by
  rw [Prelude.top,← clock_eq c P g p]
  push_cast
  ring

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.first_freq
#print axioms Erdos137.Relative.Multiplex.Clock.second_freq
#print axioms Erdos137.Relative.Multiplex.Clock.post
