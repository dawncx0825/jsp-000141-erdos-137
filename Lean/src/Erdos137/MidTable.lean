import Erdos137.MidNat
namespace Erdos137.Beal
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem entryLLLLLLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 34) : ∃ d e w, verified m d e w := by
  have hm : m = 34 := by omega
  subst m
  exact ⟨6,6,166,by decide +kernel⟩

private theorem entryLLLLLLR (m : ℕ) (hl : 35 ≤ m) (hu : m ≤ 35) : ∃ d e w, verified m d e w := by
  have hm : m = 35 := by omega
  subst m
  exact ⟨6,5,171,by decide +kernel⟩

private theorem entryLLLLLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 35) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 34
  · exact entryLLLLLLL m hl h
  · exact entryLLLLLLR m (by omega) hu

private theorem entryLLLLLR (m : ℕ) (hl : 36 ≤ m) (hu : m ≤ 36) : ∃ d e w, verified m d e w := by
  have hm : m = 36 := by omega
  subst m
  exact ⟨6,3,176,by decide +kernel⟩

private theorem entryLLLLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 36) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 35
  · exact entryLLLLLL m hl h
  · exact entryLLLLLR m (by omega) hu

private theorem entryLLLLRLL (m : ℕ) (hl : 37 ≤ m) (hu : m ≤ 37) : ∃ d e w, verified m d e w := by
  have hm : m = 37 := by omega
  subst m
  exact ⟨7,19,187,by decide +kernel⟩

private theorem entryLLLLRLR (m : ℕ) (hl : 38 ≤ m) (hu : m ≤ 38) : ∃ d e w, verified m d e w := by
  have hm : m = 38 := by omega
  subst m
  exact ⟨7,18,192,by decide +kernel⟩

private theorem entryLLLLRL (m : ℕ) (hl : 37 ≤ m) (hu : m ≤ 38) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 37
  · exact entryLLLLRLL m hl h
  · exact entryLLLLRLR m (by omega) hu

private theorem entryLLLLRR (m : ℕ) (hl : 39 ≤ m) (hu : m ≤ 39) : ∃ d e w, verified m d e w := by
  have hm : m = 39 := by omega
  subst m
  exact ⟨7,17,197,by decide +kernel⟩

private theorem entryLLLLR (m : ℕ) (hl : 37 ≤ m) (hu : m ≤ 39) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 38
  · exact entryLLLLRL m hl h
  · exact entryLLLLRR m (by omega) hu

private theorem entryLLLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 39) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 36
  · exact entryLLLLL m hl h
  · exact entryLLLLR m (by omega) hu

private theorem entryLLLRLLL (m : ℕ) (hl : 40 ≤ m) (hu : m ≤ 40) : ∃ d e w, verified m d e w := by
  have hm : m = 40 := by omega
  subst m
  exact ⟨7,16,202,by decide +kernel⟩

private theorem entryLLLRLLR (m : ℕ) (hl : 41 ≤ m) (hu : m ≤ 41) : ∃ d e w, verified m d e w := by
  have hm : m = 41 := by omega
  subst m
  exact ⟨7,15,213,by decide +kernel⟩

private theorem entryLLLRLL (m : ℕ) (hl : 40 ≤ m) (hu : m ≤ 41) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 40
  · exact entryLLLRLLL m hl h
  · exact entryLLLRLLR m (by omega) hu

private theorem entryLLLRLR (m : ℕ) (hl : 42 ≤ m) (hu : m ≤ 42) : ∃ d e w, verified m d e w := by
  have hm : m = 42 := by omega
  subst m
  exact ⟨7,14,219,by decide +kernel⟩

private theorem entryLLLRL (m : ℕ) (hl : 40 ≤ m) (hu : m ≤ 42) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 41
  · exact entryLLLRLL m hl h
  · exact entryLLLRLR m (by omega) hu

private theorem entryLLLRRLL (m : ℕ) (hl : 43 ≤ m) (hu : m ≤ 43) : ∃ d e w, verified m d e w := by
  have hm : m = 43 := by omega
  subst m
  exact ⟨7,12,229,by decide +kernel⟩

private theorem entryLLLRRLR (m : ℕ) (hl : 44 ≤ m) (hu : m ≤ 44) : ∃ d e w, verified m d e w := by
  have hm : m = 44 := by omega
  subst m
  exact ⟨7,11,235,by decide +kernel⟩

private theorem entryLLLRRL (m : ℕ) (hl : 43 ≤ m) (hu : m ≤ 44) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 43
  · exact entryLLLRRLL m hl h
  · exact entryLLLRRLR m (by omega) hu

private theorem entryLLLRRR (m : ℕ) (hl : 45 ≤ m) (hu : m ≤ 45) : ∃ d e w, verified m d e w := by
  have hm : m = 45 := by omega
  subst m
  exact ⟨7,10,240,by decide +kernel⟩

private theorem entryLLLRR (m : ℕ) (hl : 43 ≤ m) (hu : m ≤ 45) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 44
  · exact entryLLLRRL m hl h
  · exact entryLLLRRR m (by omega) hu

private theorem entryLLLR (m : ℕ) (hl : 40 ≤ m) (hu : m ≤ 45) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 42
  · exact entryLLLRL m hl h
  · exact entryLLLRR m (by omega) hu

private theorem entryLLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 45) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 39
  · exact entryLLLL m hl h
  · exact entryLLLR m (by omega) hu

private theorem entryLLRLLLL (m : ℕ) (hl : 46 ≤ m) (hu : m ≤ 46) : ∃ d e w, verified m d e w := by
  have hm : m = 46 := by omega
  subst m
  exact ⟨7,9,246,by decide +kernel⟩

private theorem entryLLRLLLR (m : ℕ) (hl : 47 ≤ m) (hu : m ≤ 47) : ∃ d e w, verified m d e w := by
  have hm : m = 47 := by omega
  subst m
  exact ⟨7,8,257,by decide +kernel⟩

private theorem entryLLRLLL (m : ℕ) (hl : 46 ≤ m) (hu : m ≤ 47) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 46
  · exact entryLLRLLLL m hl h
  · exact entryLLRLLLR m (by omega) hu

private theorem entryLLRLLR (m : ℕ) (hl : 48 ≤ m) (hu : m ≤ 48) : ∃ d e w, verified m d e w := by
  have hm : m = 48 := by omega
  subst m
  exact ⟨7,6,263,by decide +kernel⟩

private theorem entryLLRLL (m : ℕ) (hl : 46 ≤ m) (hu : m ≤ 48) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 47
  · exact entryLLRLLL m hl h
  · exact entryLLRLLR m (by omega) hu

private theorem entryLLRLRLL (m : ℕ) (hl : 49 ≤ m) (hu : m ≤ 49) : ∃ d e w, verified m d e w := by
  have hm : m = 49 := by omega
  subst m
  exact ⟨7,5,268,by decide +kernel⟩

private theorem entryLLRLRLR (m : ℕ) (hl : 50 ≤ m) (hu : m ≤ 50) : ∃ d e w, verified m d e w := by
  have hm : m = 50 := by omega
  subst m
  exact ⟨8,23,274,by decide +kernel⟩

private theorem entryLLRLRL (m : ℕ) (hl : 49 ≤ m) (hu : m ≤ 50) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 49
  · exact entryLLRLRLL m hl h
  · exact entryLLRLRLR m (by omega) hu

private theorem entryLLRLRR (m : ℕ) (hl : 51 ≤ m) (hu : m ≤ 51) : ∃ d e w, verified m d e w := by
  have hm : m = 51 := by omega
  subst m
  exact ⟨8,22,279,by decide +kernel⟩

private theorem entryLLRLR (m : ℕ) (hl : 49 ≤ m) (hu : m ≤ 51) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 50
  · exact entryLLRLRL m hl h
  · exact entryLLRLRR m (by omega) hu

private theorem entryLLRL (m : ℕ) (hl : 46 ≤ m) (hu : m ≤ 51) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 48
  · exact entryLLRLL m hl h
  · exact entryLLRLR m (by omega) hu

private theorem entryLLRRLLL (m : ℕ) (hl : 52 ≤ m) (hu : m ≤ 52) : ∃ d e w, verified m d e w := by
  have hm : m = 52 := by omega
  subst m
  exact ⟨8,21,285,by decide +kernel⟩

private theorem entryLLRRLLR (m : ℕ) (hl : 53 ≤ m) (hu : m ≤ 53) : ∃ d e w, verified m d e w := by
  have hm : m = 53 := by omega
  subst m
  exact ⟨8,20,297,by decide +kernel⟩

private theorem entryLLRRLL (m : ℕ) (hl : 52 ≤ m) (hu : m ≤ 53) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 52
  · exact entryLLRRLLL m hl h
  · exact entryLLRRLLR m (by omega) hu

private theorem entryLLRRLR (m : ℕ) (hl : 54 ≤ m) (hu : m ≤ 54) : ∃ d e w, verified m d e w := by
  have hm : m = 54 := by omega
  subst m
  exact ⟨8,19,302,by decide +kernel⟩

private theorem entryLLRRL (m : ℕ) (hl : 52 ≤ m) (hu : m ≤ 54) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 53
  · exact entryLLRRLL m hl h
  · exact entryLLRRLR m (by omega) hu

private theorem entryLLRRRLL (m : ℕ) (hl : 55 ≤ m) (hu : m ≤ 55) : ∃ d e w, verified m d e w := by
  have hm : m = 55 := by omega
  subst m
  exact ⟨8,18,308,by decide +kernel⟩

private theorem entryLLRRRLR (m : ℕ) (hl : 56 ≤ m) (hu : m ≤ 56) : ∃ d e w, verified m d e w := by
  have hm : m = 56 := by omega
  subst m
  exact ⟨8,17,314,by decide +kernel⟩

private theorem entryLLRRRL (m : ℕ) (hl : 55 ≤ m) (hu : m ≤ 56) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 55
  · exact entryLLRRRLL m hl h
  · exact entryLLRRRLR m (by omega) hu

private theorem entryLLRRRR (m : ℕ) (hl : 57 ≤ m) (hu : m ≤ 57) : ∃ d e w, verified m d e w := by
  have hm : m = 57 := by omega
  subst m
  exact ⟨8,16,320,by decide +kernel⟩

private theorem entryLLRRR (m : ℕ) (hl : 55 ≤ m) (hu : m ≤ 57) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 56
  · exact entryLLRRRL m hl h
  · exact entryLLRRRR m (by omega) hu

private theorem entryLLRR (m : ℕ) (hl : 52 ≤ m) (hu : m ≤ 57) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 54
  · exact entryLLRRL m hl h
  · exact entryLLRRR m (by omega) hu

private theorem entryLLR (m : ℕ) (hl : 46 ≤ m) (hu : m ≤ 57) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 51
  · exact entryLLRL m hl h
  · exact entryLLRR m (by omega) hu

private theorem entryLL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 57) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 45
  · exact entryLLL m hl h
  · exact entryLLR m (by omega) hu

private theorem entryLRLLLLL (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 58) : ∃ d e w, verified m d e w := by
  have hm : m = 58 := by omega
  subst m
  exact ⟨8,15,326,by decide +kernel⟩

private theorem entryLRLLLLR (m : ℕ) (hl : 59 ≤ m) (hu : m ≤ 59) : ∃ d e w, verified m d e w := by
  have hm : m = 59 := by omega
  subst m
  exact ⟨8,13,337,by decide +kernel⟩

private theorem entryLRLLLL (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 59) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 58
  · exact entryLRLLLLL m hl h
  · exact entryLRLLLLR m (by omega) hu

private theorem entryLRLLLR (m : ℕ) (hl : 60 ≤ m) (hu : m ≤ 60) : ∃ d e w, verified m d e w := by
  have hm : m = 60 := by omega
  subst m
  exact ⟨8,12,343,by decide +kernel⟩

private theorem entryLRLLL (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 60) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 59
  · exact entryLRLLLL m hl h
  · exact entryLRLLLR m (by omega) hu

private theorem entryLRLLRLL (m : ℕ) (hl : 61 ≤ m) (hu : m ≤ 61) : ∃ d e w, verified m d e w := by
  have hm : m = 61 := by omega
  subst m
  exact ⟨8,11,355,by decide +kernel⟩

private theorem entryLRLLRLR (m : ℕ) (hl : 62 ≤ m) (hu : m ≤ 62) : ∃ d e w, verified m d e w := by
  have hm : m = 62 := by omega
  subst m
  exact ⟨8,10,361,by decide +kernel⟩

private theorem entryLRLLRL (m : ℕ) (hl : 61 ≤ m) (hu : m ≤ 62) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 61
  · exact entryLRLLRLL m hl h
  · exact entryLRLLRLR m (by omega) hu

private theorem entryLRLLRR (m : ℕ) (hl : 63 ≤ m) (hu : m ≤ 63) : ∃ d e w, verified m d e w := by
  have hm : m = 63 := by omega
  subst m
  exact ⟨8,8,367,by decide +kernel⟩

private theorem entryLRLLR (m : ℕ) (hl : 61 ≤ m) (hu : m ≤ 63) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 62
  · exact entryLRLLRL m hl h
  · exact entryLRLLRR m (by omega) hu

private theorem entryLRLL (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 63) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 60
  · exact entryLRLLL m hl h
  · exact entryLRLLR m (by omega) hu

private theorem entryLRLRLLL (m : ℕ) (hl : 64 ≤ m) (hu : m ≤ 64) : ∃ d e w, verified m d e w := by
  have hm : m = 64 := by omega
  subst m
  exact ⟨8,7,373,by decide +kernel⟩

private theorem entryLRLRLLR (m : ℕ) (hl : 65 ≤ m) (hu : m ≤ 65) : ∃ d e w, verified m d e w := by
  have hm : m = 65 := by omega
  subst m
  exact ⟨9,28,379,by decide +kernel⟩

private theorem entryLRLRLL (m : ℕ) (hl : 64 ≤ m) (hu : m ≤ 65) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 64
  · exact entryLRLRLLL m hl h
  · exact entryLRLRLLR m (by omega) hu

private theorem entryLRLRLR (m : ℕ) (hl : 66 ≤ m) (hu : m ≤ 66) : ∃ d e w, verified m d e w := by
  have hm : m = 66 := by omega
  subst m
  exact ⟨9,27,385,by decide +kernel⟩

private theorem entryLRLRL (m : ℕ) (hl : 64 ≤ m) (hu : m ≤ 66) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 65
  · exact entryLRLRLL m hl h
  · exact entryLRLRLR m (by omega) hu

private theorem entryLRLRRLL (m : ℕ) (hl : 67 ≤ m) (hu : m ≤ 67) : ∃ d e w, verified m d e w := by
  have hm : m = 67 := by omega
  subst m
  exact ⟨9,26,397,by decide +kernel⟩

private theorem entryLRLRRLR (m : ℕ) (hl : 68 ≤ m) (hu : m ≤ 68) : ∃ d e w, verified m d e w := by
  have hm : m = 68 := by omega
  subst m
  exact ⟨9,25,403,by decide +kernel⟩

private theorem entryLRLRRL (m : ℕ) (hl : 67 ≤ m) (hu : m ≤ 68) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 67
  · exact entryLRLRRLL m hl h
  · exact entryLRLRRLR m (by omega) hu

private theorem entryLRLRRR (m : ℕ) (hl : 69 ≤ m) (hu : m ≤ 69) : ∃ d e w, verified m d e w := by
  have hm : m = 69 := by omega
  subst m
  exact ⟨9,24,410,by decide +kernel⟩

private theorem entryLRLRR (m : ℕ) (hl : 67 ≤ m) (hu : m ≤ 69) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 68
  · exact entryLRLRRL m hl h
  · exact entryLRLRRR m (by omega) hu

private theorem entryLRLR (m : ℕ) (hl : 64 ≤ m) (hu : m ≤ 69) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 66
  · exact entryLRLRL m hl h
  · exact entryLRLRR m (by omega) hu

private theorem entryLRL (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 69) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 63
  · exact entryLRLL m hl h
  · exact entryLRLR m (by omega) hu

private theorem entryLRRLLLL (m : ℕ) (hl : 70 ≤ m) (hu : m ≤ 70) : ∃ d e w, verified m d e w := by
  have hm : m = 70 := by omega
  subst m
  exact ⟨9,23,416,by decide +kernel⟩

private theorem entryLRRLLLR (m : ℕ) (hl : 71 ≤ m) (hu : m ≤ 71) : ∃ d e w, verified m d e w := by
  have hm : m = 71 := by omega
  subst m
  exact ⟨9,22,428,by decide +kernel⟩

private theorem entryLRRLLL (m : ℕ) (hl : 70 ≤ m) (hu : m ≤ 71) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 70
  · exact entryLRRLLLL m hl h
  · exact entryLRRLLLR m (by omega) hu

private theorem entryLRRLLR (m : ℕ) (hl : 72 ≤ m) (hu : m ≤ 72) : ∃ d e w, verified m d e w := by
  have hm : m = 72 := by omega
  subst m
  exact ⟨9,21,434,by decide +kernel⟩

private theorem entryLRRLL (m : ℕ) (hl : 70 ≤ m) (hu : m ≤ 72) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 71
  · exact entryLRRLLL m hl h
  · exact entryLRRLLR m (by omega) hu

private theorem entryLRRLRLL (m : ℕ) (hl : 73 ≤ m) (hu : m ≤ 73) : ∃ d e w, verified m d e w := by
  have hm : m = 73 := by omega
  subst m
  exact ⟨9,19,447,by decide +kernel⟩

private theorem entryLRRLRLR (m : ℕ) (hl : 74 ≤ m) (hu : m ≤ 74) : ∃ d e w, verified m d e w := by
  have hm : m = 74 := by omega
  subst m
  exact ⟨9,18,453,by decide +kernel⟩

private theorem entryLRRLRL (m : ℕ) (hl : 73 ≤ m) (hu : m ≤ 74) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 73
  · exact entryLRRLRLL m hl h
  · exact entryLRRLRLR m (by omega) hu

private theorem entryLRRLRR (m : ℕ) (hl : 75 ≤ m) (hu : m ≤ 75) : ∃ d e w, verified m d e w := by
  have hm : m = 75 := by omega
  subst m
  exact ⟨9,17,459,by decide +kernel⟩

private theorem entryLRRLR (m : ℕ) (hl : 73 ≤ m) (hu : m ≤ 75) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 74
  · exact entryLRRLRL m hl h
  · exact entryLRRLRR m (by omega) hu

private theorem entryLRRL (m : ℕ) (hl : 70 ≤ m) (hu : m ≤ 75) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 72
  · exact entryLRRLL m hl h
  · exact entryLRRLR m (by omega) hu

private theorem entryLRRRLLL (m : ℕ) (hl : 76 ≤ m) (hu : m ≤ 76) : ∃ d e w, verified m d e w := by
  have hm : m = 76 := by omega
  subst m
  exact ⟨9,16,465,by decide +kernel⟩

private theorem entryLRRRLLR (m : ℕ) (hl : 77 ≤ m) (hu : m ≤ 77) : ∃ d e w, verified m d e w := by
  have hm : m = 77 := by omega
  subst m
  exact ⟨9,15,471,by decide +kernel⟩

private theorem entryLRRRLL (m : ℕ) (hl : 76 ≤ m) (hu : m ≤ 77) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 76
  · exact entryLRRRLLL m hl h
  · exact entryLRRRLLR m (by omega) hu

private theorem entryLRRRLR (m : ℕ) (hl : 78 ≤ m) (hu : m ≤ 78) : ∃ d e w, verified m d e w := by
  have hm : m = 78 := by omega
  subst m
  exact ⟨9,13,478,by decide +kernel⟩

private theorem entryLRRRL (m : ℕ) (hl : 76 ≤ m) (hu : m ≤ 78) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 77
  · exact entryLRRRLL m hl h
  · exact entryLRRRLR m (by omega) hu

private theorem entryLRRRRL (m : ℕ) (hl : 79 ≤ m) (hu : m ≤ 79) : ∃ d e w, verified m d e w := by
  have hm : m = 79 := by omega
  subst m
  exact ⟨9,12,490,by decide +kernel⟩

private theorem entryLRRRRR (m : ℕ) (hl : 80 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  have hm : m = 80 := by omega
  subst m
  exact ⟨9,11,497,by decide +kernel⟩

private theorem entryLRRRR (m : ℕ) (hl : 79 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 79
  · exact entryLRRRRL m hl h
  · exact entryLRRRRR m (by omega) hu

private theorem entryLRRR (m : ℕ) (hl : 76 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 78
  · exact entryLRRRL m hl h
  · exact entryLRRRR m (by omega) hu

private theorem entryLRR (m : ℕ) (hl : 70 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 75
  · exact entryLRRL m hl h
  · exact entryLRRR m (by omega) hu

private theorem entryLR (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 69
  · exact entryLRL m hl h
  · exact entryLRR m (by omega) hu

private theorem entryL (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 80) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 57
  · exact entryLL m hl h
  · exact entryLR m (by omega) hu

private theorem entryRLLLLLL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 81) : ∃ d e w, verified m d e w := by
  have hm : m = 81 := by omega
  subst m
  exact ⟨9,9,503,by decide +kernel⟩

private theorem entryRLLLLLR (m : ℕ) (hl : 82 ≤ m) (hu : m ≤ 82) : ∃ d e w, verified m d e w := by
  have hm : m = 82 := by omega
  subst m
  exact ⟨10,33,509,by decide +kernel⟩

private theorem entryRLLLLL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 82) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 81
  · exact entryRLLLLLL m hl h
  · exact entryRLLLLLR m (by omega) hu

private theorem entryRLLLLR (m : ℕ) (hl : 83 ≤ m) (hu : m ≤ 83) : ∃ d e w, verified m d e w := by
  have hm : m = 83 := by omega
  subst m
  exact ⟨10,32,522,by decide +kernel⟩

private theorem entryRLLLL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 83) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 82
  · exact entryRLLLLL m hl h
  · exact entryRLLLLR m (by omega) hu

private theorem entryRLLLRLL (m : ℕ) (hl : 84 ≤ m) (hu : m ≤ 84) : ∃ d e w, verified m d e w := by
  have hm : m = 84 := by omega
  subst m
  exact ⟨10,31,529,by decide +kernel⟩

private theorem entryRLLLRLR (m : ℕ) (hl : 85 ≤ m) (hu : m ≤ 85) : ∃ d e w, verified m d e w := by
  have hm : m = 85 := by omega
  subst m
  exact ⟨10,30,535,by decide +kernel⟩

private theorem entryRLLLRL (m : ℕ) (hl : 84 ≤ m) (hu : m ≤ 85) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 84
  · exact entryRLLLRLL m hl h
  · exact entryRLLLRLR m (by omega) hu

private theorem entryRLLLRR (m : ℕ) (hl : 86 ≤ m) (hu : m ≤ 86) : ∃ d e w, verified m d e w := by
  have hm : m = 86 := by omega
  subst m
  exact ⟨10,29,541,by decide +kernel⟩

private theorem entryRLLLR (m : ℕ) (hl : 84 ≤ m) (hu : m ≤ 86) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 85
  · exact entryRLLLRL m hl h
  · exact entryRLLLRR m (by omega) hu

private theorem entryRLLL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 86) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 83
  · exact entryRLLLL m hl h
  · exact entryRLLLR m (by omega) hu

private theorem entryRLLRLLL (m : ℕ) (hl : 87 ≤ m) (hu : m ≤ 87) : ∃ d e w, verified m d e w := by
  have hm : m = 87 := by omega
  subst m
  exact ⟨10,28,548,by decide +kernel⟩

private theorem entryRLLRLLR (m : ℕ) (hl : 88 ≤ m) (hu : m ≤ 88) : ∃ d e w, verified m d e w := by
  have hm : m = 88 := by omega
  subst m
  exact ⟨10,27,554,by decide +kernel⟩

private theorem entryRLLRLL (m : ℕ) (hl : 87 ≤ m) (hu : m ≤ 88) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 87
  · exact entryRLLRLLL m hl h
  · exact entryRLLRLLR m (by omega) hu

private theorem entryRLLRLR (m : ℕ) (hl : 89 ≤ m) (hu : m ≤ 89) : ∃ d e w, verified m d e w := by
  have hm : m = 89 := by omega
  subst m
  exact ⟨10,26,567,by decide +kernel⟩

private theorem entryRLLRL (m : ℕ) (hl : 87 ≤ m) (hu : m ≤ 89) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 88
  · exact entryRLLRLL m hl h
  · exact entryRLLRLR m (by omega) hu

private theorem entryRLLRRLL (m : ℕ) (hl : 90 ≤ m) (hu : m ≤ 90) : ∃ d e w, verified m d e w := by
  have hm : m = 90 := by omega
  subst m
  exact ⟨10,24,574,by decide +kernel⟩

private theorem entryRLLRRLR (m : ℕ) (hl : 91 ≤ m) (hu : m ≤ 91) : ∃ d e w, verified m d e w := by
  have hm : m = 91 := by omega
  subst m
  exact ⟨10,23,580,by decide +kernel⟩

private theorem entryRLLRRL (m : ℕ) (hl : 90 ≤ m) (hu : m ≤ 91) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 90
  · exact entryRLLRRLL m hl h
  · exact entryRLLRRLR m (by omega) hu

private theorem entryRLLRRR (m : ℕ) (hl : 92 ≤ m) (hu : m ≤ 92) : ∃ d e w, verified m d e w := by
  have hm : m = 92 := by omega
  subst m
  exact ⟨10,22,587,by decide +kernel⟩

private theorem entryRLLRR (m : ℕ) (hl : 90 ≤ m) (hu : m ≤ 92) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 91
  · exact entryRLLRRL m hl h
  · exact entryRLLRRR m (by omega) hu

private theorem entryRLLR (m : ℕ) (hl : 87 ≤ m) (hu : m ≤ 92) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 89
  · exact entryRLLRL m hl h
  · exact entryRLLRR m (by omega) hu

private theorem entryRLL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 92) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 86
  · exact entryRLLL m hl h
  · exact entryRLLR m (by omega) hu

private theorem entryRLRLLLL (m : ℕ) (hl : 93 ≤ m) (hu : m ≤ 93) : ∃ d e w, verified m d e w := by
  have hm : m = 93 := by omega
  subst m
  exact ⟨10,21,593,by decide +kernel⟩

private theorem entryRLRLLLR (m : ℕ) (hl : 94 ≤ m) (hu : m ≤ 94) : ∃ d e w, verified m d e w := by
  have hm : m = 94 := by omega
  subst m
  exact ⟨10,20,600,by decide +kernel⟩

private theorem entryRLRLLL (m : ℕ) (hl : 93 ≤ m) (hu : m ≤ 94) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 93
  · exact entryRLRLLLL m hl h
  · exact entryRLRLLLR m (by omega) hu

private theorem entryRLRLLR (m : ℕ) (hl : 95 ≤ m) (hu : m ≤ 95) : ∃ d e w, verified m d e w := by
  have hm : m = 95 := by omega
  subst m
  exact ⟨10,18,606,by decide +kernel⟩

private theorem entryRLRLL (m : ℕ) (hl : 93 ≤ m) (hu : m ≤ 95) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 94
  · exact entryRLRLLL m hl h
  · exact entryRLRLLR m (by omega) hu

private theorem entryRLRLRLL (m : ℕ) (hl : 96 ≤ m) (hu : m ≤ 96) : ∃ d e w, verified m d e w := by
  have hm : m = 96 := by omega
  subst m
  exact ⟨10,17,613,by decide +kernel⟩

private theorem entryRLRLRLR (m : ℕ) (hl : 97 ≤ m) (hu : m ≤ 97) : ∃ d e w, verified m d e w := by
  have hm : m = 97 := by omega
  subst m
  exact ⟨10,16,626,by decide +kernel⟩

private theorem entryRLRLRL (m : ℕ) (hl : 96 ≤ m) (hu : m ≤ 97) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 96
  · exact entryRLRLRLL m hl h
  · exact entryRLRLRLR m (by omega) hu

private theorem entryRLRLRR (m : ℕ) (hl : 98 ≤ m) (hu : m ≤ 98) : ∃ d e w, verified m d e w := by
  have hm : m = 98 := by omega
  subst m
  exact ⟨10,15,633,by decide +kernel⟩

private theorem entryRLRLR (m : ℕ) (hl : 96 ≤ m) (hu : m ≤ 98) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 97
  · exact entryRLRLRL m hl h
  · exact entryRLRLRR m (by omega) hu

private theorem entryRLRL (m : ℕ) (hl : 93 ≤ m) (hu : m ≤ 98) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 95
  · exact entryRLRLL m hl h
  · exact entryRLRLR m (by omega) hu

private theorem entryRLRRLLL (m : ℕ) (hl : 99 ≤ m) (hu : m ≤ 99) : ∃ d e w, verified m d e w := by
  have hm : m = 99 := by omega
  subst m
  exact ⟨10,13,639,by decide +kernel⟩

private theorem entryRLRRLLR (m : ℕ) (hl : 100 ≤ m) (hu : m ≤ 100) : ∃ d e w, verified m d e w := by
  have hm : m = 100 := by omega
  subst m
  exact ⟨10,12,646,by decide +kernel⟩

private theorem entryRLRRLL (m : ℕ) (hl : 99 ≤ m) (hu : m ≤ 100) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 99
  · exact entryRLRRLLL m hl h
  · exact entryRLRRLLR m (by omega) hu

private theorem entryRLRRLR (m : ℕ) (hl : 101 ≤ m) (hu : m ≤ 101) : ∃ d e w, verified m d e w := by
  have hm : m = 101 := by omega
  subst m
  exact ⟨11,39,659,by decide +kernel⟩

private theorem entryRLRRL (m : ℕ) (hl : 99 ≤ m) (hu : m ≤ 101) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 100
  · exact entryRLRRLL m hl h
  · exact entryRLRRLR m (by omega) hu

private theorem entryRLRRRL (m : ℕ) (hl : 102 ≤ m) (hu : m ≤ 102) : ∃ d e w, verified m d e w := by
  have hm : m = 102 := by omega
  subst m
  exact ⟨11,38,666,by decide +kernel⟩

private theorem entryRLRRRR (m : ℕ) (hl : 103 ≤ m) (hu : m ≤ 103) : ∃ d e w, verified m d e w := by
  have hm : m = 103 := by omega
  subst m
  exact ⟨11,37,679,by decide +kernel⟩

private theorem entryRLRRR (m : ℕ) (hl : 102 ≤ m) (hu : m ≤ 103) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 102
  · exact entryRLRRRL m hl h
  · exact entryRLRRRR m (by omega) hu

private theorem entryRLRR (m : ℕ) (hl : 99 ≤ m) (hu : m ≤ 103) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 101
  · exact entryRLRRL m hl h
  · exact entryRLRRR m (by omega) hu

private theorem entryRLR (m : ℕ) (hl : 93 ≤ m) (hu : m ≤ 103) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 98
  · exact entryRLRL m hl h
  · exact entryRLRR m (by omega) hu

private theorem entryRL (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 103) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 92
  · exact entryRLL m hl h
  · exact entryRLR m (by omega) hu

private theorem entryRRLLLLL (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 104) : ∃ d e w, verified m d e w := by
  have hm : m = 104 := by omega
  subst m
  exact ⟨11,35,686,by decide +kernel⟩

private theorem entryRRLLLLR (m : ℕ) (hl : 105 ≤ m) (hu : m ≤ 105) : ∃ d e w, verified m d e w := by
  have hm : m = 105 := by omega
  subst m
  exact ⟨11,34,693,by decide +kernel⟩

private theorem entryRRLLLL (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 105) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 104
  · exact entryRRLLLLL m hl h
  · exact entryRRLLLLR m (by omega) hu

private theorem entryRRLLLR (m : ℕ) (hl : 106 ≤ m) (hu : m ≤ 106) : ∃ d e w, verified m d e w := by
  have hm : m = 106 := by omega
  subst m
  exact ⟨11,33,700,by decide +kernel⟩

private theorem entryRRLLL (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 106) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 105
  · exact entryRRLLLL m hl h
  · exact entryRRLLLR m (by omega) hu

private theorem entryRRLLRLL (m : ℕ) (hl : 107 ≤ m) (hu : m ≤ 107) : ∃ d e w, verified m d e w := by
  have hm : m = 107 := by omega
  subst m
  exact ⟨11,32,713,by decide +kernel⟩

private theorem entryRRLLRLR (m : ℕ) (hl : 108 ≤ m) (hu : m ≤ 108) : ∃ d e w, verified m d e w := by
  have hm : m = 108 := by omega
  subst m
  exact ⟨11,31,720,by decide +kernel⟩

private theorem entryRRLLRL (m : ℕ) (hl : 107 ≤ m) (hu : m ≤ 108) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 107
  · exact entryRRLLRLL m hl h
  · exact entryRRLLRLR m (by omega) hu

private theorem entryRRLLRR (m : ℕ) (hl : 109 ≤ m) (hu : m ≤ 109) : ∃ d e w, verified m d e w := by
  have hm : m = 109 := by omega
  subst m
  exact ⟨11,30,733,by decide +kernel⟩

private theorem entryRRLLR (m : ℕ) (hl : 107 ≤ m) (hu : m ≤ 109) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 108
  · exact entryRRLLRL m hl h
  · exact entryRRLLRR m (by omega) hu

private theorem entryRRLL (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 109) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 106
  · exact entryRRLLL m hl h
  · exact entryRRLLR m (by omega) hu

private theorem entryRRLRLLL (m : ℕ) (hl : 110 ≤ m) (hu : m ≤ 110) : ∃ d e w, verified m d e w := by
  have hm : m = 110 := by omega
  subst m
  exact ⟨11,29,740,by decide +kernel⟩

private theorem entryRRLRLLR (m : ℕ) (hl : 111 ≤ m) (hu : m ≤ 111) : ∃ d e w, verified m d e w := by
  have hm : m = 111 := by omega
  subst m
  exact ⟨11,27,747,by decide +kernel⟩

private theorem entryRRLRLL (m : ℕ) (hl : 110 ≤ m) (hu : m ≤ 111) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 110
  · exact entryRRLRLLL m hl h
  · exact entryRRLRLLR m (by omega) hu

private theorem entryRRLRLR (m : ℕ) (hl : 112 ≤ m) (hu : m ≤ 112) : ∃ d e w, verified m d e w := by
  have hm : m = 112 := by omega
  subst m
  exact ⟨11,26,754,by decide +kernel⟩

private theorem entryRRLRL (m : ℕ) (hl : 110 ≤ m) (hu : m ≤ 112) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 111
  · exact entryRRLRLL m hl h
  · exact entryRRLRLR m (by omega) hu

private theorem entryRRLRRLL (m : ℕ) (hl : 113 ≤ m) (hu : m ≤ 113) : ∃ d e w, verified m d e w := by
  have hm : m = 113 := by omega
  subst m
  exact ⟨11,25,767,by decide +kernel⟩

private theorem entryRRLRRLR (m : ℕ) (hl : 114 ≤ m) (hu : m ≤ 114) : ∃ d e w, verified m d e w := by
  have hm : m = 114 := by omega
  subst m
  exact ⟨11,24,774,by decide +kernel⟩

private theorem entryRRLRRL (m : ℕ) (hl : 113 ≤ m) (hu : m ≤ 114) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 113
  · exact entryRRLRRLL m hl h
  · exact entryRRLRRLR m (by omega) hu

private theorem entryRRLRRR (m : ℕ) (hl : 115 ≤ m) (hu : m ≤ 115) : ∃ d e w, verified m d e w := by
  have hm : m = 115 := by omega
  subst m
  exact ⟨11,23,781,by decide +kernel⟩

private theorem entryRRLRR (m : ℕ) (hl : 113 ≤ m) (hu : m ≤ 115) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 114
  · exact entryRRLRRL m hl h
  · exact entryRRLRRR m (by omega) hu

private theorem entryRRLR (m : ℕ) (hl : 110 ≤ m) (hu : m ≤ 115) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 112
  · exact entryRRLRL m hl h
  · exact entryRRLRR m (by omega) hu

private theorem entryRRL (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 115) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 109
  · exact entryRRLL m hl h
  · exact entryRRLR m (by omega) hu

private theorem entryRRRLLLL (m : ℕ) (hl : 116 ≤ m) (hu : m ≤ 116) : ∃ d e w, verified m d e w := by
  have hm : m = 116 := by omega
  subst m
  exact ⟨11,21,788,by decide +kernel⟩

private theorem entryRRRLLLR (m : ℕ) (hl : 117 ≤ m) (hu : m ≤ 117) : ∃ d e w, verified m d e w := by
  have hm : m = 117 := by omega
  subst m
  exact ⟨11,20,795,by decide +kernel⟩

private theorem entryRRRLLL (m : ℕ) (hl : 116 ≤ m) (hu : m ≤ 117) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 116
  · exact entryRRRLLLL m hl h
  · exact entryRRRLLLR m (by omega) hu

private theorem entryRRRLLR (m : ℕ) (hl : 118 ≤ m) (hu : m ≤ 118) : ∃ d e w, verified m d e w := by
  have hm : m = 118 := by omega
  subst m
  exact ⟨11,19,802,by decide +kernel⟩

private theorem entryRRRLL (m : ℕ) (hl : 116 ≤ m) (hu : m ≤ 118) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 117
  · exact entryRRRLLL m hl h
  · exact entryRRRLLR m (by omega) hu

private theorem entryRRRLRLL (m : ℕ) (hl : 119 ≤ m) (hu : m ≤ 119) : ∃ d e w, verified m d e w := by
  have hm : m = 119 := by omega
  subst m
  exact ⟨11,17,809,by decide +kernel⟩

private theorem entryRRRLRLR (m : ℕ) (hl : 120 ≤ m) (hu : m ≤ 120) : ∃ d e w, verified m d e w := by
  have hm : m = 120 := by omega
  subst m
  exact ⟨11,16,815,by decide +kernel⟩

private theorem entryRRRLRL (m : ℕ) (hl : 119 ≤ m) (hu : m ≤ 120) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 119
  · exact entryRRRLRLL m hl h
  · exact entryRRRLRLR m (by omega) hu

private theorem entryRRRLRR (m : ℕ) (hl : 121 ≤ m) (hu : m ≤ 121) : ∃ d e w, verified m d e w := by
  have hm : m = 121 := by omega
  subst m
  exact ⟨11,15,822,by decide +kernel⟩

private theorem entryRRRLR (m : ℕ) (hl : 119 ≤ m) (hu : m ≤ 121) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 120
  · exact entryRRRLRL m hl h
  · exact entryRRRLRR m (by omega) hu

private theorem entryRRRL (m : ℕ) (hl : 116 ≤ m) (hu : m ≤ 121) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 118
  · exact entryRRRLL m hl h
  · exact entryRRRLR m (by omega) hu

private theorem entryRRRRLLL (m : ℕ) (hl : 122 ≤ m) (hu : m ≤ 122) : ∃ d e w, verified m d e w := by
  have hm : m = 122 := by omega
  subst m
  exact ⟨12,44,829,by decide +kernel⟩

private theorem entryRRRRLLR (m : ℕ) (hl : 123 ≤ m) (hu : m ≤ 123) : ∃ d e w, verified m d e w := by
  have hm : m = 123 := by omega
  subst m
  exact ⟨12,43,836,by decide +kernel⟩

private theorem entryRRRRLL (m : ℕ) (hl : 122 ≤ m) (hu : m ≤ 123) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 122
  · exact entryRRRRLLL m hl h
  · exact entryRRRRLLR m (by omega) hu

private theorem entryRRRRLR (m : ℕ) (hl : 124 ≤ m) (hu : m ≤ 124) : ∃ d e w, verified m d e w := by
  have hm : m = 124 := by omega
  subst m
  exact ⟨12,42,843,by decide +kernel⟩

private theorem entryRRRRL (m : ℕ) (hl : 122 ≤ m) (hu : m ≤ 124) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 123
  · exact entryRRRRLL m hl h
  · exact entryRRRRLR m (by omega) hu

private theorem entryRRRRRL (m : ℕ) (hl : 125 ≤ m) (hu : m ≤ 125) : ∃ d e w, verified m d e w := by
  have hm : m = 125 := by omega
  subst m
  exact ⟨12,41,850,by decide +kernel⟩

private theorem entryRRRRRR (m : ℕ) (hl : 126 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  have hm : m = 126 := by omega
  subst m
  exact ⟨12,40,857,by decide +kernel⟩

private theorem entryRRRRR (m : ℕ) (hl : 125 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 125
  · exact entryRRRRRL m hl h
  · exact entryRRRRRR m (by omega) hu

private theorem entryRRRR (m : ℕ) (hl : 122 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 124
  · exact entryRRRRL m hl h
  · exact entryRRRRR m (by omega) hu

private theorem entryRRR (m : ℕ) (hl : 116 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 121
  · exact entryRRRL m hl h
  · exact entryRRRR m (by omega) hu

private theorem entryRR (m : ℕ) (hl : 104 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 115
  · exact entryRRL m hl h
  · exact entryRRR m (by omega) hu

private theorem entryR (m : ℕ) (hl : 81 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 103
  · exact entryRL m hl h
  · exact entryRR m (by omega) hu

theorem midTable (m : ℕ) (hl : 34 ≤ m) (hu : m ≤ 126) : ∃ d e w, verified m d e w := by
  by_cases h : m ≤ 80
  · exact entryL m hl h
  · exact entryR m (by omega) hu

end Erdos137.Beal
