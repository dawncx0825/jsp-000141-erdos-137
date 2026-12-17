import Erdos137.ClassPell

namespace Erdos137

/-- One Pell equation for a split row. The candidate list precedes the
modulo-six test and can be used without any congruence hypothesis. -/
structure PellRow where
  row : ℕ
  A : ℕ
  d : ℕ
  R : ℕ
  mask : ℕ
  cert : PellCert
  candidates : List ℕ

def PellRow.allowed (r : PellRow) : List ℕ :=
  r.candidates.filter (fun x => r.mask.testBit (x%6))

def PellRow.ok (r : PellRow) : Bool :=
  pellCheck r.A r.d r.R r.candidates.contains r.cert

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def pellChunk00 : List PellRow := [
  ⟨0,125,1,336413832,34,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,22),(true,5),(false,1),(true,1),(false,5),(true,2)],[83204]⟩,
  ⟨0,125,2,336413832,34,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1),(false,1),(true,1),(false,9),(true,1),(false,14),(true,1),(false,3)],[]⟩,
  ⟨0,125,3,336413832,34,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,5),(true,19),(false,5),(true,2),(false,4)],[]⟩,
  ⟨0,125,6,336413832,34,.inr [(false,4),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,2),(false,54),(true,2),(false,1),(true,1),(false,2),(true,3),(false,1),(true,1),(false,8),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,1)],[101]⟩,
  ⟨0,343,1,157792284,34,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,5),(false,1),(true,11),(false,1),(true,1),(false,21)],[7050459]⟩,
  ⟨0,343,2,157792284,34,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,52),(true,5),(false,4),(true,1),(false,1),(true,3),(false,2),(true,1)],[3977]⟩,
  ⟨0,343,3,157792284,34,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,12),(true,64),(false,6)],[]⟩,
  ⟨0,343,6,157792284,34,.inr [(false,7),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1),(false,2),(true,1),(false,2),(true,90),(false,2),(true,1),(false,2),(true,1),(false,4),(true,1),(false,1),(true,1),(false,1),(true,1)],[]⟩,
  ⟨0,1331,1,57071963,34,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1),(true,2),(false,1),(true,35),(false,1),(true,2),(false,1)],[]⟩,
  ⟨0,1331,2,57071963,34,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,4),(true,1),(false,1),(true,1),(false,5),(true,11),(false,3)],[]⟩,
  ⟨0,1331,3,57071963,34,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,7),(false,7),(true,1),(false,3),(true,5),(false,2)],[19094989]⟩,
  ⟨0,1331,6,57071963,34,.inr [(false,14),(true,1),(false,8),(true,2),(false,3),(true,1),(false,2),(true,6),(false,1),(true,1),(false,17),(true,2),(false,1),(true,35),(false,9)],[]⟩,
  ⟨0,2197,1,39190771,34,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,30),(false,1),(true,22),(false,2),(true,6)],[]⟩,
  ⟨0,2197,2,39190771,34,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1),(true,3),(false,3),(true,3),(false,3),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨0,2197,3,39190771,34,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3),(true,1),(false,3),(true,2),(false,11),(true,5)],[]⟩,
  ⟨0,2197,6,39190771,34,.inr [(false,19),(true,7),(false,2),(true,1),(false,1),(true,1),(false,1),(true,1),(false,20),(true,3),(false,1),(true,10),(false,5),(true,1),(false,1),(true,24)],[]⟩,
  ⟨0,4913,1,21431189,34,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,17),(true,2),(false,1),(true,1),(false,2),(true,2),(false,1)],[]⟩,
  ⟨0,4913,2,21431189,34,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,2),(false,1),(true,2),(false,1),(true,10),(false,3),(true,1),(false,1)],[]⟩,
  ⟨0,4913,3,21431189,34,.inr [(false,40),(true,2),(false,7),(true,2),(false,1),(true,47),(false,1),(true,7),(false,2),(true,1),(false,1),(true,5),(false,3),(true,12)],[]⟩,
  ⟨0,4913,6,21431189,34,.inr [(false,28),(true,1),(false,1),(true,1),(false,1),(true,2),(false,48),(true,1),(false,2),(true,30),(false,1),(true,7),(false,2),(true,2),(false,5),(true,1)],[]⟩,
  ⟨0,6859,1,16686327,34,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,9),(true,4)],[]⟩,
  ⟨0,6859,2,16686327,34,.inr [(false,58),(true,1),(false,1),(true,3),(false,1),(true,1),(false,6),(true,3),(false,17),(true,1),(false,2),(true,2),(false,1),(true,4),(false,1),(true,2),(false,1),(true,12)],[]⟩,
  ⟨0,6859,3,16686327,34,.inr [(false,47),(true,1),(false,4),(true,2),(false,2),(true,1),(false,3),(true,3),(false,35),(true,1),(false,1),(true,3),(false,1),(true,40),(false,2)],[]⟩,
  ⟨0,6859,6,16686327,34,.inr [(false,33),(true,1),(false,4),(true,3),(false,1),(true,1),(false,11),(true,40),(false,2),(true,17),(false,1),(true,18),(false,1)],[]⟩,
  ⟨0,12167,1,10855972,34,.inr [(false,110),(true,3),(false,3),(true,2),(false,8),(true,19),(false,1),(true,14),(false,1),(true,4),(false,5),(true,5),(false,1)],[]⟩,
  ⟨0,12167,2,10855972,34,.inr [(false,77),(true,1),(false,310),(true,1),(false,154),(true,1),(false,222)],[1, 48671]⟩,
  ⟨0,12167,3,10855972,34,.inr [(false,63),(true,1),(false,2),(true,6),(false,29),(true,4),(false,3),(true,1),(false,6),(true,5),(false,2),(true,8),(false,1)],[]⟩]

private theorem pellChunk00_ok : pellChunk00.all PellRow.ok = true := by decide +kernel

private def pellChunk01 : List PellRow := [
  ⟨0,12167,6,10855972,34,.inr [(false,45),(true,31),(false,1),(true,3),(false,2),(true,5),(false,1),(true,5),(false,4),(true,2),(false,2),(true,4),(false,2),(true,1),(false,2)],[]⟩,
  ⟨0,15625,1,8998939,34,.inl 125,[]⟩,
  ⟨0,15625,2,8998939,34,.inr [(false,88),(true,2),(false,1),(true,1),(false,2),(true,1),(false,4),(true,1),(false,49),(true,1),(false,2),(true,6),(false,1),(true,2),(false,1),(true,3),(false,1),(true,1),(false,1)],[]⟩,
  ⟨0,15625,3,8998939,34,.inr [(false,72),(true,5),(false,1),(true,12),(false,3),(true,2),(false,8),(true,4),(false,2),(true,1),(false,8),(true,1),(false,1),(true,7)],[]⟩,
  ⟨0,15625,6,8998939,34,.inr [(false,51),(true,32),(false,4),(true,1),(false,1),(true,5),(false,1),(true,23),(false,1),(true,1),(false,1),(true,5),(false,8),(true,1)],[]⟩,
  ⟨0,24389,1,6444079,34,.inr [(false,156),(true,5),(false,1),(true,8),(false,11),(true,23),(false,1),(true,14),(false,1),(true,1),(false,1),(true,9)],[]⟩,
  ⟨0,24389,2,6444079,34,.inr [(false,110),(true,2),(false,3),(true,146),(false,1),(true,20),(false,24),(true,2),(false,5)],[]⟩,
  ⟨0,24389,3,6444079,34,.inr [(false,90),(true,6),(false,13),(true,1),(false,2),(true,2),(false,1),(true,1),(false,3),(true,4),(false,1),(true,1),(false,27),(true,1),(false,3)],[]⟩,
  ⟨0,24389,6,6444079,34,.inr [(false,63),(true,1),(false,3),(true,10),(false,11),(true,3),(false,9),(true,152),(false,1),(true,2)],[]⟩,
  ⟨0,29791,1,5546161,34,.inr [(false,172),(true,1),(false,1),(true,1),(false,1),(true,56),(false,1),(true,14),(false,38),(true,3),(false,2),(true,4)],[]⟩,
  ⟨0,29791,2,5546161,34,.inr [(false,122),(true,21),(false,4),(true,1),(false,1),(true,16),(false,3),(true,1),(false,1),(true,2),(false,1),(true,1),(false,12),(true,3)],[]⟩,
  ⟨0,29791,3,5546161,34,.inr [(false,99),(true,1),(false,1),(true,1),(false,6),(true,2),(false,4),(true,1),(false,2),(true,4),(false,1),(true,1),(false,2),(true,2),(false,1),(true,1),(false,5),(true,1),(false,8)],[]⟩,
  ⟨0,29791,6,5546161,34,.inr [(false,70),(true,2),(false,6),(true,2),(false,3),(true,4),(false,1),(true,2),(false,1),(true,1),(false,49),(true,6),(false,5)],[]⟩,
  ⟨0,42875,1,4220882,34,.inr [(false,207),(true,15),(false,1),(true,12),(false,2),(true,2),(false,1),(true,2),(false,8),(true,12),(false,10)],[]⟩,
  ⟨0,42875,2,4220882,34,.inr [(false,146),(true,2),(false,2),(true,2),(false,5),(true,1),(false,1),(true,3),(false,1),(true,2),(false,2),(true,1),(false,5),(true,3),(false,1),(true,1),(false,1),(true,7),(false,1)],[]⟩,
  ⟨0,42875,3,4220882,34,.inr [(false,119),(true,1),(false,1),(true,4),(false,1),(true,2),(false,1),(true,3),(false,3),(true,5),(false,1),(true,1),(false,9),(true,3),(false,1),(true,1),(false,6),(true,1)],[]⟩,
  ⟨0,42875,6,4220882,34,.inr [(false,84),(true,1),(false,1),(true,7),(false,14),(true,1),(false,1),(true,3),(false,5),(true,1),(false,4),(true,1),(false,3),(true,4),(false,2),(true,1)],[]⟩,
  ⟨0,50653,1,3724795,34,.inr [(false,225),(true,16),(false,13),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,3),(true,12),(false,4),(true,1)],[]⟩,
  ⟨0,50653,2,3724795,34,.inr [(false,159),(true,6),(false,1),(true,126),(false,2),(true,5),(false,2),(true,1),(false,12),(true,9)],[]⟩,
  ⟨0,50653,3,3724795,34,.inr [(false,129),(true,1),(false,15),(true,1),(false,1),(true,2),(false,4),(true,1),(false,1),(true,6),(false,3),(true,2),(false,8),(true,1),(false,9)],[]⟩,
  ⟨0,50653,6,3724795,34,.inr [(false,91),(true,1),(false,7),(true,2),(false,2),(true,1),(false,2),(true,2),(false,2),(true,3),(false,18),(true,2),(false,1),(true,1),(false,6),(true,1)],[]⟩,
  ⟨0,68921,1,2956600,34,.inr [(false,262),(true,1),(false,1),(true,8),(false,2),(true,1),(false,1),(true,32),(false,4),(true,1),(false,1),(true,6),(false,1),(true,1),(false,1),(true,3),(false,1)],[]⟩,
  ⟨0,68921,2,2956600,34,.inr [(false,185),(true,1),(false,1),(true,1),(false,2),(true,1),(false,7),(true,1),(false,4),(true,4),(false,1),(true,81),(false,1),(true,2),(false,3),(true,1)],[]⟩,
  ⟨0,68921,3,2956600,34,.inr [(false,151),(true,1),(false,1),(true,3),(false,26),(true,2),(false,6),(true,10),(false,15),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨0,68921,6,2956600,34,.inr [(false,107),(true,5),(false,1),(true,1),(false,1),(true,19),(false,7),(true,5),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,7)],[]⟩,
  ⟨0,79507,1,2656148,34,.inr [(false,281),(true,1),(false,32),(true,5),(false,1),(true,2),(false,1),(true,1),(false,1),(true,2),(false,26),(true,2),(false,8)],[]⟩,
  ⟨0,79507,2,2656148,34,.inr [(false,199),(true,2),(false,1),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,2),(false,10),(true,1),(false,20),(true,1),(false,1),(true,1),(false,2)],[]⟩]

private theorem pellChunk01_ok : pellChunk01.all PellRow.ok = true := by decide +kernel

private def pellChunk02 : List PellRow := [
  ⟨0,79507,3,2656148,34,.inr [(false,162),(true,1),(false,3),(true,1),(false,7),(true,1),(false,5),(true,2),(false,2),(true,2),(false,5),(true,24),(false,4),(true,1)],[]⟩,
  ⟨0,79507,6,2656148,34,.inr [(false,115),(true,8),(false,1),(true,3),(false,1),(true,6),(false,23),(true,3),(false,1),(true,3),(false,4),(true,1),(false,3)],[]⟩,
  ⟨0,103823,1,2174383,34,.inr [(false,322),(true,4),(false,1),(true,1),(false,1),(true,2),(false,1),(true,4),(false,11),(true,1),(false,18),(true,27),(false,1)],[]⟩,
  ⟨0,103823,2,2174383,34,.inr [(false,227),(true,1),(false,5),(true,3),(false,2),(true,11),(false,3),(true,1),(false,26),(true,20),(false,1)],[]⟩,
  ⟨0,103823,3,2174383,34,.inr [(false,186),(true,31),(false,1),(true,7),(false,1),(true,24),(false,2),(true,11),(false,1),(true,1),(false,1),(true,3)],[]⟩,
  ⟨0,103823,6,2174383,34,.inr [(false,131),(true,1),(false,1),(true,5),(false,5),(true,1),(false,1),(true,1),(false,4),(true,27),(false,2),(true,11),(false,3)],[]⟩,
  ⟨0,117649,1,1979771,34,.inl 343,[]⟩,
  ⟨0,117649,2,1979771,34,.inr [(false,242),(true,1),(false,1),(true,6),(false,6),(true,1),(false,12),(true,1),(false,4),(true,10),(false,8),(true,2),(false,1)],[]⟩,
  ⟨0,117649,3,1979771,34,.inr [(false,198),(true,32),(false,9),(true,25),(false,1),(true,2),(false,1),(true,1),(false,3),(true,2),(false,2),(true,1)],[]⟩,
  ⟨0,117649,6,1979771,34,.inr [(false,140),(true,34),(false,3),(true,2),(false,5),(true,3),(false,2),(true,33),(false,1),(true,5)],[]⟩,
  ⟨0,148877,1,1659341,34,.inr [(false,385),(true,1),(false,5),(true,2),(false,17),(true,2),(false,15),(true,1),(false,13),(true,1),(false,9),(true,1)],[]⟩,
  ⟨0,148877,2,1659341,34,.inr [(false,272),(true,1),(false,5),(true,31),(false,1),(true,13),(false,1),(true,1),(false,2),(true,1),(false,1),(true,5),(false,1),(true,3),(false,1)],[]⟩,
  ⟨0,148877,3,1659341,34,.inr [(false,222),(true,1),(false,3),(true,3),(false,5),(true,2),(false,1),(true,1),(false,1),(true,2),(false,2),(true,20),(false,6),(true,1),(false,2)],[]⟩,
  ⟨0,148877,6,1659341,34,.inr [(false,157),(true,1),(false,1),(true,11),(false,2),(true,6),(false,4),(true,2),(false,7),(true,6),(false,1),(true,8),(false,1)],[]⟩,
  ⟨0,166375,1,1526652,34,.inr [(false,407),(true,1),(false,8),(true,5),(false,1),(true,42),(false,10),(true,20),(false,1),(true,2)],[]⟩,
  ⟨0,166375,2,1526652,34,.inr [(false,288),(true,2),(false,2),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1),(true,3),(false,4),(true,1),(false,4),(true,7),(false,10),(true,1)],[]⟩,
  ⟨0,166375,3,1526652,34,.inr [(false,235),(true,2),(false,60),(true,1),(false,14),(true,4),(false,1),(true,3),(false,2),(true,1),(false,1),(true,3),(false,1)],[]⟩,
  ⟨0,166375,6,1526652,34,.inr [(false,166),(true,1),(false,1),(true,11),(false,1),(true,1),(false,6),(true,3),(false,1),(true,1),(false,1),(true,1),(false,1),(true,15),(false,1),(true,8)],[]⟩,
  ⟨0,205379,1,1303584,34,.inr [(false,453),(true,5),(false,3),(true,39),(false,10),(true,1),(false,1),(true,17),(false,1),(true,1),(false,1),(true,1)],[]⟩,
  ⟨0,205379,2,1303584,34,.inr [(false,320),(true,2),(false,4),(true,1),(false,2),(true,2),(false,5),(true,1),(false,3),(true,3),(false,3),(true,2),(false,3),(true,1),(false,3),(true,1)],[]⟩,
  ⟨0,205379,3,1303584,34,.inr [(false,261),(true,1),(false,1),(true,1),(false,5),(true,3),(false,1),(true,1),(false,3),(true,17),(false,2),(true,1),(false,3),(true,1),(false,2),(true,3)],[]⟩,
  ⟨0,205379,6,1303584,34,.inr [(false,185),(true,76),(false,1),(true,1),(false,4),(true,10),(false,1),(true,2),(false,1),(true,1),(false,24)],[]⟩,
  ⟨0,226981,1,1209384,34,.inr [(false,476),(true,2),(false,2),(true,1),(false,5),(true,2),(false,1),(true,1),(false,5),(true,1),(false,4),(true,26),(false,3),(true,1)],[]⟩,
  ⟨0,226981,2,1209384,34,.inr [(false,336),(true,1),(false,7),(true,1),(false,1),(true,2),(false,2),(true,5),(false,1),(true,1),(false,12),(true,1),(false,3),(true,1),(false,14)],[]⟩,
  ⟨0,226981,3,1209384,34,.inr [(false,275),(true,15),(false,1),(true,1),(false,3),(true,5),(false,2),(true,2),(false,1),(true,8),(false,6),(true,5)],[]⟩,
  ⟨0,226981,6,1209384,34,.inr [(false,194),(true,2),(false,1166),(true,2),(false,258)],[]⟩,
  ⟨0,274625,1,1048337,34,.inr [(false,524),(true,21),(false,2),(true,1),(false,1),(true,2),(false,1),(true,16),(false,2),(true,5),(false,1),(true,2),(false,1),(true,1),(false,1)],[]⟩]

private theorem pellChunk02_ok : pellChunk02.all PellRow.ok = true := by decide +kernel

private def pellChunk03 : List PellRow := [
  ⟨0,274625,2,1048337,34,.inr [(false,370),(true,1),(false,1),(true,3),(false,1),(true,7),(false,1),(true,2),(false,4),(true,25),(false,1),(true,3),(false,2),(true,2),(false,1)],[]⟩,
  ⟨0,274625,3,1048337,34,.inr [(false,302),(true,1),(false,1),(true,3),(false,1),(true,3),(false,2),(true,1),(false,2),(true,1),(false,1),(true,1),(false,5),(true,1),(false,4),(true,10),(false,2)],[]⟩,
  ⟨0,274625,6,1048337,34,.inr [(false,213),(true,1),(false,16),(true,233),(false,3),(true,62),(false,1)],[]⟩,
  ⟨0,300763,1,979237,34,.inr [(false,548),(true,2),(false,2),(true,1),(false,1),(true,2),(false,1),(true,16),(false,1),(true,2),(false,4),(true,1),(false,1),(true,1),(false,1),(true,17)],[]⟩,
  ⟨0,300763,2,979237,34,.inr [(false,387),(true,1),(false,3),(true,1),(false,3),(true,2),(false,2),(true,1),(false,9),(true,1),(false,10),(true,1),(false,3),(true,9),(false,1)],[]⟩,
  ⟨0,300763,3,979237,34,.inr [(false,316),(true,1),(false,1),(true,1),(false,2),(true,2),(false,1),(true,78),(false,2),(true,4),(false,1),(true,9),(false,4)],[]⟩,
  ⟨0,300763,6,979237,34,.inr [(false,223),(true,1),(false,8),(true,5),(false,1),(true,4),(false,1),(true,1),(false,4),(true,1),(false,2),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1)],[]⟩,
  ⟨0,357911,1,859458,34,.inr [(false,598),(true,3),(false,1),(true,8),(false,1),(true,2),(false,23),(true,1),(false,1),(true,2),(false,2),(true,3),(false,2),(true,2)],[]⟩,
  ⟨0,357911,2,859458,34,.inr [(false,423),(true,31),(false,1),(true,12),(false,2),(true,5),(false,1),(true,7),(false,3),(true,5)],[]⟩,
  ⟨0,357911,3,859458,34,.inr [(false,345),(true,2),(false,2),(true,10),(false,1),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,1),(false,6),(true,1),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨0,357911,6,859458,34,.inr [(false,244),(true,4),(false,4),(true,1),(false,1),(true,1),(false,6),(true,1),(false,1),(true,10),(false,1),(true,23),(false,3)],[]⟩,
  ⟨0,389017,1,807383,34,.inr [(false,623),(true,1),(false,2),(true,2),(false,9),(true,1),(false,2),(true,2),(false,16),(true,1),(false,8),(true,1),(false,7),(true,1)],[]⟩,
  ⟨0,389017,2,807383,34,.inr [(false,441),(true,32),(false,13),(true,1),(false,1),(true,5),(false,1),(true,11),(false,2),(true,5)],[]⟩,
  ⟨0,389017,3,807383,34,.inr [(false,360),(true,9),(false,1),(true,21),(false,2),(true,1),(false,2),(true,20),(false,4),(true,1),(false,3)],[]⟩,
  ⟨0,389017,6,807383,34,.inr [(false,254),(true,1),(false,1),(true,1),(false,2),(true,3),(false,8),(true,3),(false,1),(true,4),(false,5),(true,1),(false,1),(true,2),(false,2),(true,1),(false,1)],[]⟩,
  ⟨0,456533,1,716064,34,.inr [(false,675),(true,1),(false,2),(true,19),(false,1),(true,1),(false,5),(true,1),(false,6),(true,4),(false,2),(true,1),(false,2),(true,3)],[]⟩,
  ⟨0,456533,2,716064,34,.inr [(false,477),(true,1),(false,3),(true,2),(false,1),(true,1),(false,6),(true,2),(false,19),(true,27),(false,1),(true,1),(false,1)],[]⟩,
  ⟨0,456533,3,716064,34,.inr [(false,390),(true,10),(false,22),(true,1),(false,1),(true,1),(false,1),(true,1),(false,20),(true,2),(false,6),(true,1)],[]⟩,
  ⟨0,456533,6,716064,34,.inr [(false,275),(true,1),(false,5),(true,3),(false,45),(true,35),(false,1),(true,1),(false,3),(true,3)],[]⟩,
  ⟨0,493039,1,675920,34,.inr [(false,702),(true,5),(false,1),(true,39),(false,3),(true,2),(false,3),(true,1),(false,5),(true,4),(false,2),(true,1)],[]⟩,
  ⟨0,493039,2,675920,34,.inr [(false,496),(true,1),(false,1),(true,33),(false,1),(true,2),(false,1),(true,6),(false,1),(true,2),(false,1),(true,1),(false,4),(true,1),(false,3),(true,1)],[]⟩,
  ⟨0,493039,3,675920,34,.inr [(false,405),(true,2),(false,1),(true,1),(false,10),(true,1),(false,6),(true,1),(false,9),(true,1),(false,3),(true,1),(false,6),(true,1),(false,2)],[]⟩,
  ⟨0,493039,6,675920,34,.inr [(false,286),(true,1),(false,1),(true,1),(false,13),(true,6),(false,1),(true,2),(false,1),(true,4),(false,1),(true,2),(false,3),(true,1),(false,4),(true,1)],[]⟩,
  ⟨0,571787,1,604826,34,.inr [(false,756),(true,6),(false,40),(true,1),(false,2),(true,2),(false,2),(true,2),(false,4),(true,4),(false,2)],[]⟩,
  ⟨0,571787,2,604826,34,.inr [(false,534),(true,1),(false,2),(true,4),(false,2),(true,2),(false,4),(true,7),(false,1),(true,1),(false,4),(true,2),(false,4),(true,1),(false,1)],[]⟩,
  ⟨0,571787,3,604826,34,.inr [(false,436),(true,1),(false,1),(true,2),(false,1),(true,16),(false,5),(true,2),(false,1),(true,1),(false,14),(true,2),(false,1),(true,1),(false,1)],[]⟩,
  ⟨0,571787,6,604826,34,.inr [(false,308),(true,1),(false,2),(true,2),(false,1),(true,2),(false,5),(true,1),(false,1),(true,6),(false,9),(true,4),(false,7)],[]⟩]

private theorem pellChunk03_ok : pellChunk03.all PellRow.ok = true := by decide +kernel

private def pellChunk04 : List PellRow := [
  ⟨0,614125,1,573276,34,.inr [(false,783),(true,1),(false,1),(true,1),(false,19),(true,1),(false,21),(true,1),(false,3),(true,4),(false,2),(true,10)],[]⟩,
  ⟨0,614125,2,573276,34,.inr [(false,554),(true,7),(false,1),(true,1),(false,3),(true,2),(false,2),(true,10),(false,1),(true,1),(false,28),(true,3)],[]⟩,
  ⟨0,614125,3,573276,34,.inr [(false,452),(true,2),(false,4),(true,4),(false,1),(true,1),(false,15),(true,1),(false,2),(true,2),(false,1),(true,3),(false,10)],[]⟩,
  ⟨0,614125,6,573276,34,.inr [(false,319),(true,1),(false,12),(true,1),(false,25),(true,2),(false,1),(true,2),(false,1),(true,1),(false,1),(true,3),(false,1),(true,3),(false,2)],[]⟩,
  ⟨0,704969,1,516926,34,.inr [(false,839),(true,1),(false,1),(true,1),(false,1),(true,1),(false,22),(true,2),(false,1),(true,1),(false,1),(true,3),(false,1),(true,18),(false,1),(true,2)],[]⟩,
  ⟨0,704969,2,516926,34,.inr [(false,593),(true,1),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,9),(false,3),(true,4),(false,3),(true,2),(false,1)],[]⟩,
  ⟨0,704969,3,516926,34,.inr [(false,484),(true,1),(false,3),(true,8),(false,3),(true,1),(false,1),(true,2),(false,1),(true,1),(false,1),(true,9),(false,3),(true,2),(false,1),(true,1)],[]⟩,
  ⟨0,704969,6,516926,34,.inr [(false,342),(true,1),(false,3),(true,2),(false,4),(true,3),(false,273),(true,1),(false,10),(true,1)],[]⟩,
  ⟨0,753571,1,491714,34,.inr [(false,868),(true,11),(false,1),(true,4),(false,3),(true,1),(false,3),(true,5),(false,1),(true,2),(false,1),(true,1),(false,2),(true,2),(false,1)],[]⟩,
  ⟨0,753571,2,491714,34,.inr [(false,613),(true,1),(false,4),(true,1),(false,4),(true,1),(false,65),(true,1),(false,1),(true,7),(false,2),(true,6)],[]⟩,
  ⟨0,753571,3,491714,34,.inr [(false,501),(true,5),(false,3),(true,2),(false,2),(true,3),(false,1),(true,1),(false,2),(true,1),(false,1),(true,7),(false,14)],[]⟩,
  ⟨0,753571,6,491714,34,.inr [(false,354),(true,2),(false,1),(true,1),(false,6),(true,6),(false,4),(true,1),(false,6),(true,1),(false,2),(true,2),(false,2),(true,1),(false,1)],[]⟩,
  ⟨0,857375,1,446352,34,.inr [(false,925),(true,1),(false,17),(true,2),(false,1),(true,39),(false,1),(true,1),(false,2),(true,2),(false,2),(true,2),(false,2)],[]⟩,
  ⟨0,857375,2,446352,34,.inr [(false,654),(true,1),(false,2),(true,1),(false,7),(true,2),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1),(false,1),(true,1),(false,8),(true,1),(false,3),(true,1)],[]⟩,
  ⟨0,857375,3,446352,34,.inr [(false,534),(true,1),(false,1),(true,2),(false,7),(true,2),(false,1),(true,1),(false,2),(true,7),(false,6),(true,5),(false,1),(true,1),(false,1)],[]⟩,
  ⟨0,857375,6,446352,34,.inr [(false,378),(true,63),(false,1),(true,7),(false,1),(true,50),(false,12),(true,1)],[]⟩,
  ⟨0,912673,1,425912,34,.inr [(false,955),(true,2),(false,1),(true,18),(false,3),(true,1),(false,70),(true,26)],[]⟩,
  ⟨0,912673,2,425912,34,.inr [(false,675),(true,1),(false,1),(true,8),(false,1),(true,4),(false,2),(true,10),(false,2),(true,17),(false,2),(true,2)],[]⟩,
  ⟨0,912673,3,425912,34,.inr [(false,551),(true,1),(false,1),(true,3),(false,3),(true,14),(false,6),(true,1),(false,3),(true,1),(false,9),(true,3)],[]⟩,
  ⟨0,912673,6,425912,34,.inr [(false,390),(true,64),(false,9),(true,51),(false,3),(true,4)],[]⟩,
  ⟨1,3,1,368609688,34,.inr [(false,1),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2)],[1, 4, 15, 56, 209, 780, 2911, 10864, 40545, 151316, 564719, 2107560, 7865521, 29354524, 109552575]⟩,
  ⟨1,3,2,368609688,34,.inr [(false,1),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,3)],[]⟩,
  ⟨1,3,3,368609688,34,.inl 3,[]⟩,
  ⟨1,3,6,368609688,34,.inr [(true,1),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2)],[]⟩,
  ⟨1,375,1,9860166,34,.inr [(false,19),(true,2),(false,1),(true,2),(false,1),(true,5),(false,1),(true,2),(false,1),(true,2),(false,38),(true,2),(false,1),(true,2),(false,1),(true,5),(false,1),(true,2),(false,1)],[781]⟩,
  ⟨1,375,2,9860166,34,.inr [(false,13),(true,1),(false,2),(true,3),(false,1),(true,7),(false,18),(true,7),(false,1),(true,3),(false,2),(true,1),(false,26),(true,1)],[]⟩,
  ⟨1,375,3,9860166,34,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,22),(true,5)],[]⟩]

private theorem pellChunk04_ok : pellChunk04.all PellRow.ok = true := by decide +kernel

private def pellChunk05 : List PellRow := [
  ⟨1,375,6,9860166,34,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1),(false,1),(true,1),(false,9),(true,1),(false,1)],[]⟩,
  ⟨1,1029,1,4624834,34,.inr [(false,32),(true,12),(false,1),(true,4),(false,2),(true,2),(false,1),(true,3),(false,15),(true,1),(false,3),(true,2),(false,1),(true,11)],[]⟩,
  ⟨1,1029,2,4624834,34,.inr [(false,22),(true,1),(false,2),(true,6),(false,1),(true,1),(false,1),(true,4),(false,8),(true,30),(false,8),(true,4),(false,1)],[]⟩,
  ⟨1,1029,3,4624834,34,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,5),(false,1),(true,11),(false,1)],[]⟩,
  ⟨1,1029,6,4624834,34,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,52),(true,5),(false,4)],[]⟩,
  ⟨1,3993,1,1672758,34,.inr [(false,63),(true,5),(false,3),(true,1),(false,7),(true,7),(false,3),(true,3),(false,1),(true,1),(false,1),(true,2),(false,2),(true,3),(false,1)],[]⟩,
  ⟨1,3993,2,1672758,34,.inr [(false,44),(true,1),(false,2),(true,6),(false,1),(true,4),(false,2),(true,1),(false,1),(true,5),(false,5),(true,1),(false,3),(true,1),(false,1),(true,9)],[]⟩,
  ⟨1,3993,3,1672758,34,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1),(true,2),(false,1),(true,5)],[]⟩,
  ⟨1,3993,6,1672758,34,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,4),(true,1),(false,1),(true,1),(false,5)],[]⟩,
  ⟨1,6591,1,1148667,34,.inr [(false,81),(true,5),(false,2),(true,2),(false,6),(true,11),(false,2),(true,3),(false,1),(true,3),(false,1),(true,6),(false,1)],[]⟩,
  ⟨1,6591,2,1148667,34,.inr [(false,57),(true,2),(false,2),(true,5),(false,1),(true,4),(false,6),(true,1),(false,3),(true,32),(false,1),(true,1),(false,3)],[]⟩,
  ⟨1,6591,3,1148667,34,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,30),(false,1),(true,8)],[]⟩,
  ⟨1,6591,6,1148667,34,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1),(true,3),(false,3),(true,2)],[]⟩,
  ⟨1,14739,1,628140,34,.inr [(false,121),(true,2),(false,2),(true,8),(false,1),(true,15),(false,3),(true,2),(false,2),(true,6),(false,1),(true,1),(false,2)],[]⟩,
  ⟨1,14739,2,628140,34,.inr [(false,85),(true,1),(false,5),(true,2),(false,15),(true,1),(false,8),(true,10),(false,3),(true,2),(false,2),(true,1)],[]⟩,
  ⟨1,14739,3,628140,34,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,17),(true,1)],[]⟩,
  ⟨1,14739,6,628140,34,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,2),(false,1),(true,2),(false,1),(true,2)],[]⟩,
  ⟨1,20577,1,489070,34,.inr [(false,143),(true,2),(false,4),(true,4),(false,1),(true,9),(false,11),(true,1),(false,5),(true,1),(false,3),(true,3)],[]⟩,
  ⟨1,20577,2,489070,34,.inr [(false,101),(true,2),(false,3),(true,5),(false,3),(true,1),(false,2),(true,13),(false,6),(true,5),(false,1),(true,1)],[]⟩,
  ⟨1,20577,3,489070,34,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨1,20577,6,489070,34,.inr [(false,58),(true,1),(false,1),(true,3),(false,1),(true,1),(false,6),(true,3),(false,17),(true,1),(false,2),(true,2),(false,1),(true,4),(false,1)],[]⟩,
  ⟨1,36501,1,318184,34,.inr [(false,191),(true,19),(false,9),(true,1),(false,2),(true,1),(false,11),(true,1),(false,1),(true,2),(false,1),(true,1),(false,2)],[]⟩,
  ⟨1,36501,2,318184,34,.inr [(false,135),(true,10),(false,1),(true,1),(false,2),(true,4),(false,1),(true,1),(false,3),(true,1),(false,1),(true,2),(false,1),(true,7),(false,2)],[]⟩,
  ⟨1,36501,3,318184,34,.inr [(false,110),(true,3),(false,3),(true,2),(false,8),(true,19),(false,1),(true,14),(false,1),(true,4)],[]⟩,
  ⟨1,36501,6,318184,34,.inr [(false,77),(true,1),(false,310),(true,1),(false,154),(true,1),(false,5)],[]⟩,
  ⟨1,46875,1,263755,34,.inr [(false,216),(true,1),(false,1),(true,38),(false,1),(true,6),(false,2),(true,1),(false,2),(true,1),(false,8),(true,1),(false,2),(true,1)],[]⟩,
  ⟨1,46875,2,263755,34,.inr [(false,153),(true,10),(false,1),(true,2),(false,1),(true,5),(false,1),(true,1),(false,3),(true,7),(false,1),(true,7),(false,1)],[]⟩]

private theorem pellChunk05_ok : pellChunk05.all PellRow.ok = true := by decide +kernel

private def pellChunk06 : List PellRow := [
  ⟨1,46875,3,263755,34,.inl 375,[]⟩,
  ⟨1,46875,6,263755,34,.inr [(false,88),(true,2),(false,1),(true,1),(false,2),(true,1),(false,4),(true,1),(false,49),(true,1),(false,2),(true,6),(false,1),(true,1)],[]⟩,
  ⟨1,73167,1,188873,34,.inr [(false,270),(true,2),(false,41),(true,8),(false,1),(true,2),(false,2),(true,1),(false,5),(true,1),(false,3)],[]⟩,
  ⟨1,73167,2,188873,34,.inr [(false,191),(true,3),(false,1),(true,2),(false,1),(true,2),(false,3),(true,2),(false,3),(true,1),(false,2),(true,2),(false,1),(true,13)],[]⟩,
  ⟨1,73167,3,188873,34,.inr [(false,156),(true,5),(false,1),(true,8),(false,11),(true,23),(false,1),(true,12)],[]⟩,
  ⟨1,73167,6,188873,34,.inr [(false,110),(true,2),(false,3),(true,146),(false,1),(true,20),(false,8)],[]⟩,
  ⟨1,89373,1,162555,34,.inr [(false,298),(true,1),(false,20),(true,2),(false,1),(true,4),(false,2),(true,1),(false,5),(true,8),(false,1),(true,1),(false,1)],[]⟩,
  ⟨1,89373,2,162555,34,.inr [(false,211),(true,2),(false,1),(true,1),(false,4),(true,3),(false,2),(true,9),(false,1),(true,1),(false,16),(true,2)],[]⟩,
  ⟨1,89373,3,162555,34,.inr [(false,172),(true,1),(false,1),(true,1),(false,1),(true,56),(false,1),(true,14),(false,37)],[]⟩,
  ⟨1,89373,6,162555,34,.inr [(false,122),(true,21),(false,4),(true,1),(false,1),(true,16),(false,3),(true,1),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨1,128625,1,123712,34,.inr [(false,358),(true,1),(false,1),(true,1),(false,4),(true,11),(false,1),(true,16),(false,1),(true,1),(false,2),(true,1),(false,3),(true,1)],[]⟩,
  ⟨1,128625,2,123712,34,.inr [(false,253),(true,1),(false,1),(true,2),(false,43),(true,1),(false,2),(true,2),(false,1),(true,1),(false,1),(true,1),(false,1),(true,3),(false,1)],[]⟩,
  ⟨1,128625,3,123712,34,.inr [(false,207),(true,15),(false,1),(true,12),(false,2),(true,2),(false,1),(true,2),(false,8),(true,3)],[]⟩,
  ⟨1,128625,6,123712,34,.inr [(false,146),(true,2),(false,2),(true,2),(false,5),(true,1),(false,1),(true,3),(false,1),(true,2),(false,2),(true,1),(false,5),(true,3)],[]⟩,
  ⟨1,151959,1,109172,34,.inr [(false,389),(true,1),(false,4),(true,1),(false,1),(true,7),(false,1),(true,1),(false,1),(true,19),(false,1),(true,6),(false,2)],[]⟩,
  ⟨1,151959,2,109172,34,.inr [(false,275),(true,1),(false,1),(true,1),(false,4),(true,5),(false,4),(true,10),(false,6),(true,5)],[]⟩,
  ⟨1,151959,3,109172,34,.inr [(false,225),(true,16),(false,13),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,3),(true,2)],[]⟩,
  ⟨1,151959,6,109172,34,.inr [(false,159),(true,6),(false,1),(true,126),(false,2),(true,5),(false,2),(true,1),(false,2)],[]⟩,
  ⟨2,125,1,375149,8,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,4)],[83204]⟩,
  ⟨2,125,2,375149,8,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1),(false,1)],[]⟩,
  ⟨2,125,3,375149,8,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,5)],[]⟩,
  ⟨2,125,6,375149,8,.inr [(false,4),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,2),(false,54),(true,2),(false,1),(true,1),(false,2),(true,3),(false,1)],[101]⟩,
  ⟨2,343,1,226471,8,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,4)],[]⟩,
  ⟨2,343,2,226471,8,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,52),(true,1)],[3977]⟩,
  ⟨2,343,3,226471,8,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,6)],[]⟩,
  ⟨2,343,6,226471,8,.inr [(false,7),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1),(false,2),(true,1),(false,2),(true,90),(false,1)],[]⟩,
  ⟨2,1331,1,114966,8,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1)],[]⟩]

private theorem pellChunk06_ok : pellChunk06.all PellRow.ok = true := by decide +kernel

private def pellChunk07 : List PellRow := [
  ⟨2,1331,2,114966,8,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,4),(true,1)],[]⟩,
  ⟨2,1331,3,114966,8,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,6)],[]⟩,
  ⟨2,1331,6,114966,8,.inr [(false,14),(true,1),(false,8),(true,2),(false,3),(true,1),(false,2),(true,6),(false,1),(true,1),(false,17),(true,1)],[]⟩,
  ⟨2,2197,1,89483,8,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,23)],[]⟩,
  ⟨2,2197,2,89483,8,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1),(true,2)],[]⟩,
  ⟨2,2197,3,89483,8,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3),(true,1)],[]⟩,
  ⟨2,2197,6,89483,8,.inr [(false,19),(true,7),(false,2),(true,1),(false,1),(true,1),(false,1),(true,1),(false,20),(true,3),(false,1),(true,6)],[]⟩,
  ⟨2,4913,1,59839,8,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,3)],[]⟩,
  ⟨2,4913,2,59839,8,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,2),(false,1)],[]⟩,
  ⟨2,4913,3,59839,8,.inr [(false,40),(true,2),(false,7),(true,2),(false,1),(true,47),(false,1),(true,7),(false,2),(true,1)],[]⟩,
  ⟨2,4913,6,59839,8,.inr [(false,28),(true,1),(false,1),(true,1),(false,1),(true,2),(false,48),(true,1),(false,2),(true,30)],[]⟩,
  ⟨2,27,1,807194,42,.inr [(false,5),(true,5),(false,10),(true,5),(false,10),(true,5),(false,10),(true,5)],[5, 260, 13515, 702520]⟩,
  ⟨2,27,2,807194,42,.inr [(false,3),(true,1),(false,2),(true,14),(false,2),(true,1),(false,6),(true,1),(false,2),(true,14),(false,2),(true,1),(false,5)],[]⟩,
  ⟨2,27,3,807194,42,.inl 9,[]⟩,
  ⟨2,27,6,807194,42,.inr [(false,2),(true,8),(false,4),(true,8),(false,4),(true,8),(false,4),(true,8),(false,2)],[]⟩,
  ⟨2,3375,1,72197,42,.inr [(false,58),(true,10),(false,1),(true,1),(false,4),(true,8),(false,12),(true,1),(false,3),(true,1)],[]⟩,
  ⟨2,3375,2,72197,42,.inr [(false,41),(true,12),(false,1),(true,1),(false,1),(true,2),(false,5),(true,1),(false,2),(true,2),(false,3),(true,1),(false,3)],[]⟩,
  ⟨2,3375,3,72197,42,.inr [(false,33),(true,1),(false,1),(true,5),(false,1),(true,1),(false,2),(true,7),(false,16),(true,1),(false,1),(true,1),(false,2)],[]⟩,
  ⟨2,3375,6,72197,42,.inr [(false,23),(true,1),(false,2),(true,1),(false,1),(true,6),(false,1),(true,2),(false,1),(true,1),(false,1),(true,4),(false,1),(true,1),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨2,9261,1,43584,42,.inr [(false,96),(true,4),(false,3),(true,1),(false,2),(true,9),(false,3),(true,1),(false,4),(true,1),(false,1),(true,1)],[]⟩,
  ⟨2,9261,2,43584,42,.inr [(false,68),(true,20),(false,1),(true,13),(false,2),(true,1),(false,2),(true,9),(false,1)],[]⟩,
  ⟨2,9261,3,43584,42,.inr [(false,55),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,2),(true,2),(false,1),(true,1),(false,5),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨2,9261,6,43584,42,.inr [(false,39),(true,3),(false,2),(true,11),(false,1),(true,1),(false,1),(true,15),(false,10)],[]⟩,
  ⟨2,35937,1,22125,42,.inr [(false,189),(true,1),(false,1),(true,3),(false,23),(true,2),(false,2),(true,3),(false,2),(true,1),(false,1)],[]⟩,
  ⟨2,35937,2,22125,42,.inr [(false,134),(true,21),(false,2),(true,3),(false,1),(true,16),(false,1),(true,1),(false,2)],[]⟩,
  ⟨2,35937,3,22125,42,.inr [(false,109),(true,2),(false,4),(true,2),(false,1),(true,2),(false,1),(true,3),(false,1),(true,1),(false,1),(true,5),(false,1),(true,1)],[]⟩,
  ⟨2,35937,6,22125,42,.inr [(false,77),(true,2),(false,1),(true,1),(false,4),(true,3),(false,5),(true,2),(false,2),(true,1),(false,2),(true,2)],[]⟩]

private theorem pellChunk07_ok : pellChunk07.all PellRow.ok = true := by decide +kernel

private def pellChunk08 : List PellRow := [
  ⟨2,59319,1,17221,42,.inr [(false,243),(true,1),(false,1),(true,4),(false,19),(true,3),(false,1),(true,4),(false,2),(true,1)],[]⟩,
  ⟨2,59319,2,17221,42,.inr [(false,172),(true,4),(false,1),(true,1),(false,3),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1),(true,2),(false,2),(true,3)],[]⟩,
  ⟨2,59319,3,17221,42,.inr [(false,140),(true,1),(false,1),(true,1),(false,1),(true,1),(false,1),(true,4),(false,1),(true,2),(false,4),(true,3),(false,1),(true,3)],[]⟩,
  ⟨2,59319,6,17221,42,.inr [(false,99),(true,2),(false,3),(true,8),(false,1),(true,1),(false,4),(true,3),(false,1),(true,3),(false,1)],[]⟩,
  ⟨3,2,1,1368549052,34,.inr [(false,1),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2)],[2, 12, 70, 408, 2378, 13860, 80782, 470832, 2744210, 15994428, 93222358, 543339720]⟩,
  ⟨3,2,2,1368549052,34,.inl 2,[]⟩,
  ⟨3,2,3,1368549052,34,.inr [(true,1),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2)],[1, 11, 109, 1079, 10681, 105731, 1046629, 10360559, 102558961, 1015229051]⟩,
  ⟨3,2,6,1368549052,34,.inr [(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨3,250,1,36608156,34,.inr [(false,15),(true,1),(false,4),(true,3),(false,3),(true,4),(false,1),(true,30),(false,1),(true,4),(false,3),(true,3),(false,4),(true,1),(false,13)],[2496966]⟩,
  ⟨3,250,2,36608156,34,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,22),(true,5),(false,1),(true,1),(false,1)],[]⟩,
  ⟨3,250,3,36608156,34,.inr [(false,9),(true,7),(false,1),(true,3),(false,2),(true,1),(false,26),(true,1),(false,2),(true,3),(false,1),(true,7),(false,18),(true,7)],[]⟩,
  ⟨3,250,6,36608156,34,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,5),(true,19),(false,5)],[]⟩,
  ⟨3,686,1,17170770,34,.inr [(false,26),(true,5),(false,4),(true,1),(false,1),(true,3),(false,2),(true,10),(false,26),(true,10),(false,2),(true,3),(false,1)],[]⟩,
  ⟨3,686,2,17170770,34,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,5),(false,1),(true,11),(false,1),(true,1),(false,1)],[]⟩,
  ⟨3,686,3,17170770,34,.inr [(false,15),(true,8),(false,4),(true,1),(false,1),(true,1),(false,6),(true,2),(false,1),(true,44),(false,1),(true,2),(false,6),(true,1),(false,1),(true,1),(false,1)],[]⟩,
  ⟨3,686,6,17170770,34,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,12),(true,45)],[]⟩,
  ⟨3,2662,1,6210503,34,.inr [(false,51),(true,1),(false,1),(true,2),(false,6),(true,1),(false,33),(true,1),(false,1),(true,7),(false,2),(true,3),(false,11),(true,3)],[]⟩,
  ⟨3,2662,2,6210503,34,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1),(true,2),(false,1),(true,21)],[]⟩,
  ⟨3,2662,3,6210503,34,.inr [(false,29),(true,1),(false,3),(true,1),(false,2),(true,1),(false,1),(true,2),(false,1),(true,13),(false,35),(true,1),(false,2),(true,17),(false,1),(true,1)],[]⟩,
  ⟨3,2662,6,6210503,34,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,7),(false,7),(true,1),(false,3),(true,1)],[]⟩,
  ⟨3,4394,1,4264693,34,.inr [(false,66),(true,3),(false,2),(true,12),(false,1),(true,4),(false,1),(true,5),(false,5),(true,7),(false,1),(true,1),(false,1),(true,1),(false,5)],[]⟩,
  ⟨3,4394,2,4264693,34,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,30),(false,1),(true,22),(false,1)],[]⟩,
  ⟨3,4394,3,4264693,34,.inr [(false,38),(true,3),(false,1),(true,2),(false,4),(true,3),(false,10),(true,7),(false,1),(true,4),(false,1),(true,1),(false,2),(true,3),(false,1),(true,1)],[]⟩,
  ⟨3,4394,6,4264693,34,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3),(true,1),(false,3),(true,2),(false,6)],[]⟩,
  ⟨3,9826,1,2332116,34,.inr [(false,99),(true,7),(false,1),(true,12),(false,2),(true,1),(false,12),(true,1),(false,1),(true,5),(false,2),(true,21),(false,1)],[]⟩,
  ⟨3,9826,2,2332116,34,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,17),(true,2),(false,1),(true,1)],[]⟩,
  ⟨3,9826,3,2332116,34,.inr [(false,57),(true,4),(false,2),(true,1),(false,23),(true,1),(false,5),(true,15),(false,2),(true,3),(false,1),(true,2),(false,2)],[]⟩]

private theorem pellChunk08_ok : pellChunk08.all PellRow.ok = true := by decide +kernel

private def pellChunk09 : List PellRow := [
  ⟨3,9826,6,2332116,34,.inr [(false,40),(true,2),(false,7),(true,2),(false,1),(true,47),(false,1),(true,7),(false,2),(true,1),(false,1),(true,5),(false,3),(true,1)],[]⟩,
  ⟨3,13718,1,1815786,34,.inr [(false,117),(true,8),(false,13),(true,1),(false,1),(true,1),(false,8),(true,2),(false,1),(true,5),(false,1),(true,1),(false,1),(true,6),(false,1)],[]⟩,
  ⟨3,13718,2,1815786,34,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,4)],[]⟩,
  ⟨3,13718,3,1815786,34,.inr [(false,67),(true,1),(false,1),(true,1),(false,1),(true,1),(false,3),(true,1),(false,5),(true,80),(false,1),(true,35),(false,1),(true,1)],[]⟩,
  ⟨3,13718,6,1815786,34,.inr [(false,47),(true,1),(false,4),(true,2),(false,2),(true,1),(false,3),(true,3),(false,35),(true,1),(false,1),(true,3),(false,1),(true,11)],[]⟩,
  ⟨3,24334,1,1181334,34,.inr [(false,155),(true,1),(false,154),(true,1),(false,310),(true,1),(false,23)],[156]⟩,
  ⟨3,24334,2,1181334,34,.inr [(false,110),(true,3),(false,3),(true,2),(false,8),(true,19),(false,1),(true,14),(false,1),(true,4),(false,3)],[]⟩,
  ⟨3,24334,3,1181334,34,.inr [(false,90),(true,15),(false,1),(true,7),(false,1),(true,11),(false,1),(true,2),(false,8),(true,1),(false,4),(true,2),(false,1)],[]⟩,
  ⟨3,24334,6,1181334,34,.inr [(false,63),(true,1),(false,2),(true,6),(false,29),(true,4),(false,3),(true,1),(false,6),(true,5),(false,2),(true,1)],[]⟩,
  ⟨3,31250,1,979253,34,.inr [(false,176),(true,1),(false,3),(true,2),(false,10),(true,1),(false,24),(true,2),(false,1),(true,13),(false,2),(true,3)],[]⟩,
  ⟨3,31250,2,979253,34,.inl 250,[]⟩,
  ⟨3,31250,3,979253,34,.inr [(false,102),(true,16),(false,9),(true,12),(false,1),(true,11),(false,3),(true,11),(false,1)],[]⟩,
  ⟨3,31250,6,979253,34,.inr [(false,72),(true,5),(false,1),(true,12),(false,3),(true,2),(false,8),(true,4),(false,2),(true,1),(false,8),(true,1)],[]⟩,
  ⟨3,48778,1,701237,34,.inr [(false,220),(true,1),(false,6),(true,73),(false,2),(true,10),(false,48),(true,1)],[]⟩,
  ⟨3,48778,2,701237,34,.inr [(false,156),(true,5),(false,1),(true,8),(false,11),(true,23),(false,1),(true,14),(false,1),(true,1),(false,1)],[]⟩,
  ⟨3,48778,3,701237,34,.inr [(false,127),(true,1),(false,1),(true,20),(false,5),(true,1),(false,1),(true,1),(false,18),(true,53)],[]⟩,
  ⟨3,48778,6,701237,34,.inr [(false,90),(true,6),(false,13),(true,1),(false,2),(true,2),(false,1),(true,1),(false,3),(true,4),(false,1),(true,1),(false,13)],[]⟩,
  ⟨3,59582,1,603526,34,.inr [(false,244),(true,10),(false,1),(true,1),(false,1),(true,1),(false,3),(true,8),(false,7),(true,6),(false,8)],[]⟩,
  ⟨3,59582,2,603526,34,.inr [(false,172),(true,1),(false,1),(true,1),(false,1),(true,56),(false,1),(true,14),(false,38),(true,3)],[]⟩,
  ⟨3,59582,3,603526,34,.inr [(false,140),(true,1),(false,12),(true,1),(false,6),(true,2),(false,2),(true,1),(false,3),(true,1),(false,24),(true,7)],[]⟩,
  ⟨3,59582,6,603526,34,.inr [(false,99),(true,1),(false,1),(true,1),(false,6),(true,2),(false,4),(true,1),(false,2),(true,4),(false,1),(true,1),(false,2),(true,2),(false,1),(true,1),(false,5)],[]⟩,
  ⟨3,85750,1,459311,34,.inr [(false,292),(true,1),(false,4),(true,1),(false,11),(true,8),(false,2),(true,2),(false,11),(true,1),(false,1),(true,4),(false,1)],[]⟩,
  ⟨3,85750,2,459311,34,.inr [(false,207),(true,15),(false,1),(true,12),(false,2),(true,2),(false,1),(true,2),(false,8),(true,12),(false,1)],[]⟩,
  ⟨3,85750,3,459311,34,.inr [(false,169),(true,15),(false,7),(true,3),(false,1),(true,1),(false,11),(true,1),(false,1),(true,1),(false,7),(true,1)],[]⟩,
  ⟨3,85750,6,459311,34,.inr [(false,119),(true,1),(false,1),(true,4),(false,1),(true,2),(false,1),(true,3),(false,3),(true,5),(false,1),(true,1),(false,9),(true,3),(false,1),(true,1)],[]⟩,
  ⟨3,101306,1,405327,34,.inr [(false,318),(true,3),(false,2),(true,63),(false,4),(true,2),(false,1),(true,2),(false,25)],[]⟩,
  ⟨3,101306,2,405327,34,.inr [(false,225),(true,16),(false,13),(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,1),(false,3),(true,11)],[]⟩]

private theorem pellChunk09_ok : pellChunk09.all PellRow.ok = true := by decide +kernel

private def pellChunk10 : List PellRow := [
  ⟨3,101306,3,405327,34,.inr [(false,183),(true,1),(false,3),(true,4),(false,1),(true,2),(false,1),(true,4),(false,1),(true,6),(false,9),(true,5),(false,2)],[]⟩,
  ⟨3,101306,6,405327,34,.inr [(false,129),(true,1),(false,15),(true,1),(false,1),(true,2),(false,4),(true,1),(false,1),(true,6),(false,3),(true,2),(false,8),(true,1)],[]⟩,
  ⟨3,137842,1,321733,34,.inr [(false,371),(true,3),(false,1),(true,2),(false,3),(true,1),(false,9),(true,2),(false,2),(true,40),(false,1),(true,2)],[]⟩,
  ⟨3,137842,2,321733,34,.inr [(false,262),(true,1),(false,1),(true,8),(false,2),(true,1),(false,1),(true,32),(false,4),(true,1),(false,1),(true,6),(false,1)],[]⟩,
  ⟨3,137842,3,321733,34,.inr [(false,214),(true,2),(false,1),(true,4),(false,1),(true,9),(false,14),(true,2),(false,1),(true,6),(false,2),(true,2)],[]⟩,
  ⟨3,137842,6,321733,34,.inr [(false,151),(true,1),(false,1),(true,3),(false,26),(true,2),(false,6),(true,10),(false,12)],[]⟩,
  ⟨3,159014,1,289038,34,.inr [(false,398),(true,1),(false,3),(true,3),(false,1),(true,3),(false,7),(true,1),(false,21),(true,1),(false,9),(true,1),(false,1)],[]⟩,
  ⟨3,159014,2,289038,34,.inr [(false,281),(true,1),(false,32),(true,5),(false,1),(true,2),(false,1),(true,1),(false,1),(true,2),(false,26),(true,1)],[]⟩,
  ⟨3,159014,3,289038,34,.inr [(false,230),(true,4),(false,2),(true,1),(false,1),(true,13),(false,11),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1),(true,1)],[]⟩,
  ⟨3,159014,6,289038,34,.inr [(false,162),(true,1),(false,3),(true,1),(false,7),(true,1),(false,5),(true,2),(false,2),(true,2),(false,5),(true,15)],[]⟩,
  ⟨3,207646,1,236613,34,.inr [(false,455),(true,1),(false,2),(true,6),(false,1),(true,22),(false,1),(true,1),(false,53),(true,4)],[]⟩,
  ⟨3,207646,2,236613,34,.inr [(false,322),(true,4),(false,1),(true,1),(false,1),(true,2),(false,1),(true,4),(false,11),(true,1),(false,18),(true,4)],[]⟩,
  ⟨3,207646,3,236613,34,.inr [(false,263),(true,11),(false,2),(true,1),(false,4),(true,1),(false,1),(true,1),(false,1),(true,13),(false,4),(true,4)],[]⟩,
  ⟨3,207646,6,236613,34,.inr [(false,186),(true,31),(false,1),(true,7),(false,1),(true,24),(false,2),(true,11),(false,1)],[]⟩,
  ⟨3,235298,1,215436,34,.inr [(false,485),(true,13),(false,3),(true,2),(false,6),(true,2),(false,2),(true,20),(false,3)],[]⟩,
  ⟨3,235298,2,215436,34,.inl 686,[]⟩,
  ⟨3,235298,3,215436,34,.inr [(false,280),(true,17),(false,6),(true,1),(false,10),(true,1),(false,1),(true,2),(false,1),(true,16),(false,1)],[]⟩,
  ⟨3,235298,6,215436,34,.inr [(false,198),(true,32),(false,9),(true,25),(false,1),(true,2),(false,1),(true,1),(false,3)],[]⟩,
  ⟨3,297754,1,180567,34,.inr [(false,545),(true,1),(false,2),(true,63),(false,1),(true,6),(false,3),(true,2),(false,3),(true,2),(false,1)],[]⟩,
  ⟨3,297754,2,180567,34,.inr [(false,385),(true,1),(false,5),(true,2),(false,17),(true,2),(false,15),(true,1),(false,13),(true,1)],[]⟩,
  ⟨3,297754,3,180567,34,.inr [(false,315),(true,23),(false,1),(true,12),(false,2),(true,4),(false,3),(true,1),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨3,297754,6,180567,34,.inr [(false,222),(true,1),(false,3),(true,3),(false,5),(true,2),(false,1),(true,1),(false,1),(true,2),(false,2),(true,20),(false,2)],[]⟩,
  ⟨4,6,1,38745320,34,.inr [(false,2),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,1)],[2, 20, 198, 1960, 19402, 192060, 1901198, 18819920]⟩,
  ⟨4,6,2,38745320,34,.inr [(false,1),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1)],[]⟩,
  ⟨4,6,3,38745320,34,.inr [(false,1),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2)],[]⟩,
  ⟨4,6,6,38745320,34,.inl 6,[]⟩,
  ⟨4,750,1,1036422,34,.inr [(false,27),(true,2),(false,1),(true,1),(false,2),(true,3),(false,1),(true,1),(false,8),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,2),(false,10)],[93122]⟩]

private theorem pellChunk10_ok : pellChunk10.all PellRow.ok = true := by decide +kernel

private def pellChunk11 : List PellRow := [
  ⟨4,750,2,1036422,34,.inr [(false,19),(true,2),(false,1),(true,2),(false,1),(true,5),(false,1),(true,2),(false,1),(true,2),(false,38),(true,2),(false,1),(true,2),(false,1),(true,2)],[]⟩,
  ⟨4,750,3,1036422,34,.inr [(false,15),(true,1),(false,4),(true,3),(false,3),(true,4),(false,1),(true,30),(false,1),(true,4),(false,3),(true,3),(false,1)],[]⟩,
  ⟨4,750,6,1036422,34,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,12)],[]⟩,
  ⟨4,2058,1,486125,34,.inr [(false,45),(true,2),(false,1),(true,2),(false,1),(true,4),(false,1),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,14),(false,1),(true,1),(false,3),(true,1)],[]⟩,
  ⟨4,2058,2,486125,34,.inr [(false,32),(true,12),(false,1),(true,4),(false,2),(true,2),(false,1),(true,3),(false,15),(true,1),(false,3),(true,2),(false,1)],[]⟩,
  ⟨4,2058,3,486125,34,.inr [(false,26),(true,5),(false,4),(true,1),(false,1),(true,3),(false,2),(true,10),(false,26),(true,4)],[]⟩,
  ⟨4,2058,6,486125,34,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,5),(false,1)],[]⟩,
  ⟨4,7986,1,175827,34,.inr [(false,89),(true,2),(false,1),(true,2),(false,1),(true,9),(false,1),(true,3),(false,1),(true,2),(false,11),(true,1),(false,1),(true,3),(false,1)],[]⟩,
  ⟨4,7986,2,175827,34,.inr [(false,63),(true,5),(false,3),(true,1),(false,7),(true,7),(false,3),(true,3),(false,1),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨4,7986,3,175827,34,.inr [(false,51),(true,1),(false,1),(true,2),(false,6),(true,1),(false,33),(true,1),(false,1),(true,7),(false,2),(true,3)],[]⟩,
  ⟨4,7986,6,175827,34,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1),(true,1)],[]⟩,
  ⟨4,13182,1,120738,34,.inr [(false,114),(true,1),(false,4),(true,2),(false,1),(true,9),(false,3),(true,2),(false,1),(true,1),(false,1),(true,15),(false,1)],[]⟩,
  ⟨4,13182,2,120738,34,.inr [(false,81),(true,5),(false,2),(true,2),(false,6),(true,11),(false,2),(true,3),(false,1),(true,3),(false,1)],[]⟩,
  ⟨4,13182,3,120738,34,.inr [(false,66),(true,3),(false,2),(true,12),(false,1),(true,4),(false,1),(true,5),(false,5),(true,6)],[]⟩,
  ⟨4,13182,6,120738,34,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,30),(false,1)],[]⟩,
  ⟨4,29478,1,66025,34,.inr [(false,171),(true,1),(false,2),(true,4),(false,7),(true,1),(false,17),(true,5),(false,6)],[]⟩,
  ⟨4,29478,2,66025,34,.inr [(false,121),(true,2),(false,2),(true,8),(false,1),(true,15),(false,3),(true,2),(false,2),(true,4)],[]⟩,
  ⟨4,29478,3,66025,34,.inr [(false,99),(true,7),(false,1),(true,12),(false,2),(true,1),(false,12),(true,1),(false,1),(true,5),(false,1)],[]⟩,
  ⟨4,29478,6,66025,34,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,3)],[]⟩,
  ⟨4,41154,1,51407,34,.inr [(false,202),(true,1),(false,6),(true,2),(false,1),(true,1),(false,1),(true,2),(false,1),(true,26),(false,3),(true,2)],[]⟩,
  ⟨4,41154,2,51407,34,.inr [(false,143),(true,2),(false,4),(true,4),(false,1),(true,9),(false,11),(true,1),(false,5),(true,1)],[]⟩,
  ⟨4,41154,3,51407,34,.inr [(false,117),(true,8),(false,13),(true,1),(false,1),(true,1),(false,8),(true,2),(false,1),(true,5)],[]⟩,
  ⟨4,41154,6,51407,34,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,2)],[]⟩,
  ⟨5,2,1,2965820,8,.inr [(false,1),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2)],[2, 12, 70, 408, 2378, 13860, 80782, 470832, 2744210]⟩,
  ⟨5,2,2,2965820,8,.inl 2,[]⟩,
  ⟨5,2,3,2965820,8,.inr [(true,1),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,4),(true,2),(false,2)],[1, 11, 109, 1079, 10681, 105731, 1046629]⟩,
  ⟨5,2,6,2965820,8,.inr [(true,1),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2),(false,1),(true,2)],[]⟩]

private theorem pellChunk11_ok : pellChunk11.all PellRow.ok = true := by decide +kernel

private def pellChunk12 : List PellRow := [
  ⟨5,250,1,265271,8,.inr [(false,15),(true,1),(false,4),(true,3),(false,3),(true,4),(false,1),(true,30),(false,1),(true,4),(false,3),(true,1)],[]⟩,
  ⟨5,250,2,265271,8,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,3)],[]⟩,
  ⟨5,250,3,265271,8,.inr [(false,9),(true,7),(false,1),(true,3),(false,2),(true,1),(false,26),(true,1),(false,2),(true,3),(false,1),(true,6)],[]⟩,
  ⟨5,250,6,265271,8,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,3)],[]⟩,
  ⟨5,686,1,160139,8,.inr [(false,26),(true,5),(false,4),(true,1),(false,1),(true,3),(false,2),(true,10),(false,26),(true,1)],[]⟩,
  ⟨5,686,2,160139,8,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,3)],[]⟩,
  ⟨5,686,3,160139,8,.inr [(false,15),(true,8),(false,4),(true,1),(false,1),(true,1),(false,6),(true,2),(false,1),(true,44),(false,1)],[]⟩,
  ⟨5,686,6,160139,8,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,4)],[]⟩,
  ⟨5,2662,1,81293,8,.inr [(false,51),(true,1),(false,1),(true,2),(false,6),(true,1),(false,33),(true,1),(false,1),(true,7),(false,2),(true,1)],[]⟩,
  ⟨5,2662,2,81293,8,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1)],[]⟩,
  ⟨5,2662,3,81293,8,.inr [(false,29),(true,1),(false,3),(true,1),(false,2),(true,1),(false,1),(true,2),(false,1),(true,13),(false,35),(true,1)],[]⟩,
  ⟨5,2662,6,81293,8,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,4)],[]⟩,
  ⟨5,4394,1,63274,8,.inr [(false,66),(true,3),(false,2),(true,12),(false,1),(true,4),(false,1),(true,5),(false,5),(true,3)],[]⟩,
  ⟨5,4394,2,63274,8,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,16)],[]⟩,
  ⟨5,4394,3,63274,8,.inr [(false,38),(true,3),(false,1),(true,2),(false,4),(true,3),(false,10),(true,7),(false,1),(true,4)],[]⟩,
  ⟨5,4394,6,63274,8,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3)],[]⟩,
  ⟨5,54,1,570772,42,.inr [(false,7),(true,2),(false,1),(true,6),(false,1),(true,2),(false,14),(true,2),(false,1),(true,6),(false,1),(true,2),(false,8)],[66, 64020]⟩,
  ⟨5,54,2,570772,42,.inr [(false,5),(true,5),(false,10),(true,5),(false,10),(true,5),(false,10),(true,4)],[]⟩,
  ⟨5,54,3,570772,42,.inr [(false,4),(true,4),(false,8),(true,4),(false,8),(true,4),(false,8),(true,4),(false,3)],[]⟩,
  ⟨5,54,6,570772,42,.inl 18,[]⟩,
  ⟨5,6750,1,51051,42,.inr [(false,82),(true,6),(false,3),(true,5),(false,2),(true,1),(false,5),(true,1),(false,7),(true,1),(false,1)],[]⟩,
  ⟨5,6750,2,51051,42,.inr [(false,58),(true,10),(false,1),(true,1),(false,4),(true,8),(false,12),(true,1),(false,3),(true,1)],[]⟩,
  ⟨5,6750,3,51051,42,.inr [(false,47),(true,2),(false,3),(true,3),(false,2),(true,1),(false,3),(true,10),(false,3),(true,1),(false,2),(true,1)],[]⟩,
  ⟨5,6750,6,51051,42,.inr [(false,33),(true,1),(false,1),(true,5),(false,1),(true,1),(false,2),(true,7),(false,16),(true,1),(false,1),(true,1),(false,1)],[]⟩,
  ⟨5,18522,1,30818,42,.inr [(false,136),(true,10),(false,2),(true,6),(false,1),(true,2),(false,5),(true,4),(false,1),(true,1)],[]⟩,
  ⟨5,18522,2,30818,42,.inr [(false,96),(true,4),(false,3),(true,1),(false,2),(true,9),(false,3),(true,1),(false,4),(true,1),(false,1),(true,1)],[]⟩,
  ⟨5,18522,3,30818,42,.inr [(false,78),(true,1),(false,1),(true,2),(false,1),(true,5),(false,3),(true,31),(false,7)],[]⟩]

private theorem pellChunk12_ok : pellChunk12.all PellRow.ok = true := by decide +kernel

private def pellChunk13 : List PellRow := [
  ⟨5,18522,6,30818,42,.inr [(false,55),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,2),(true,2),(false,1),(true,1),(false,5),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨6,125,1,1408435,20,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,16)],[83204]⟩,
  ⟨6,125,2,1408435,20,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1),(false,1),(true,1),(false,2)],[]⟩,
  ⟨6,125,3,1408435,20,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,5),(true,4)],[]⟩,
  ⟨6,125,6,1408435,20,.inr [(false,4),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,2),(false,54),(true,2),(false,1),(true,1),(false,2),(true,3),(false,1),(true,1),(false,1)],[101]⟩,
  ⟨6,343,1,660615,20,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,5),(false,1),(true,1)],[]⟩,
  ⟨6,343,2,660615,20,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,52),(true,3)],[3977]⟩,
  ⟨6,343,3,660615,20,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,12),(true,1)],[]⟩,
  ⟨6,343,6,660615,20,.inr [(false,7),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1),(false,2),(true,1),(false,2),(true,90),(false,2),(true,1)],[]⟩,
  ⟨6,1331,1,238938,20,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1),(true,2)],[]⟩,
  ⟨6,1331,2,238938,20,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,4),(true,1),(false,1)],[]⟩,
  ⟨6,1331,3,238938,20,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,7),(false,1)],[]⟩,
  ⟨6,1331,6,238938,20,.inr [(false,14),(true,1),(false,8),(true,2),(false,3),(true,1),(false,2),(true,6),(false,1),(true,1),(false,17),(true,2),(false,1)],[]⟩,
  ⟨6,2197,1,164076,20,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,30),(false,1)],[]⟩,
  ⟨6,2197,2,164076,20,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1),(true,3),(false,1)],[]⟩,
  ⟨6,2197,3,164076,20,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3),(true,1),(false,1)],[]⟩,
  ⟨6,2197,6,164076,20,.inr [(false,19),(true,7),(false,2),(true,1),(false,1),(true,1),(false,1),(true,1),(false,20),(true,3),(false,1),(true,10),(false,1)],[]⟩,
  ⟨6,4913,1,89724,20,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,4)],[]⟩,
  ⟨6,4913,2,89724,20,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,2),(false,1)],[]⟩,
  ⟨6,4913,3,89724,20,.inr [(false,40),(true,2),(false,7),(true,2),(false,1),(true,47),(false,1),(true,7),(false,2),(true,1)],[]⟩,
  ⟨6,4913,6,89724,20,.inr [(false,28),(true,1),(false,1),(true,1),(false,1),(true,2),(false,48),(true,1),(false,2),(true,30),(false,1)],[]⟩,
  ⟨6,6859,1,69859,20,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨6,6859,2,69859,20,.inr [(false,58),(true,1),(false,1),(true,3),(false,1),(true,1),(false,6),(true,3),(false,17),(true,1),(false,2),(true,2),(false,1)],[]⟩,
  ⟨6,6859,3,69859,20,.inr [(false,47),(true,1),(false,4),(true,2),(false,2),(true,1),(false,3),(true,3),(false,35),(true,1),(false,1),(true,1)],[]⟩,
  ⟨6,6859,6,69859,20,.inr [(false,33),(true,1),(false,4),(true,3),(false,1),(true,1),(false,11),(true,40),(false,2),(true,1)],[]⟩,
  ⟨6,12167,1,45449,20,.inr [(false,110),(true,3),(false,3),(true,2),(false,8),(true,19),(false,1),(true,10)],[]⟩,
  ⟨6,12167,2,45449,20,.inr [(false,77),(true,1),(false,310),(true,1),(false,144)],[1]⟩]

private theorem pellChunk13_ok : pellChunk13.all PellRow.ok = true := by decide +kernel

private def pellChunk14 : List PellRow := [
  ⟨6,12167,3,45449,20,.inr [(false,63),(true,1),(false,2),(true,6),(false,29),(true,4),(false,3),(true,1),(false,4)],[]⟩,
  ⟨6,12167,6,45449,20,.inr [(false,45),(true,31),(false,1),(true,3),(false,2),(true,5),(false,1),(true,5),(false,4)],[]⟩,
  ⟨6,15625,1,37675,20,.inl 125,[]⟩,
  ⟨6,15625,2,37675,20,.inr [(false,88),(true,2),(false,1),(true,1),(false,2),(true,1),(false,4),(true,1),(false,49),(true,1),(false,2),(true,2)],[]⟩,
  ⟨6,15625,3,37675,20,.inr [(false,72),(true,5),(false,1),(true,12),(false,3),(true,2),(false,8),(true,4),(false,1)],[]⟩,
  ⟨6,15625,6,37675,20,.inr [(false,51),(true,32),(false,4),(true,1),(false,1),(true,5),(false,1),(true,18)],[]⟩,
  ⟨6,24389,1,26978,20,.inr [(false,156),(true,5),(false,1),(true,8),(false,11),(true,23),(false,1)],[]⟩,
  ⟨6,24389,2,26978,20,.inr [(false,110),(true,2),(false,3),(true,146),(false,1),(true,20),(false,1)],[]⟩,
  ⟨6,24389,3,26978,20,.inr [(false,90),(true,6),(false,13),(true,1),(false,2),(true,2),(false,1),(true,1),(false,3),(true,4),(false,1)],[]⟩,
  ⟨6,24389,6,26978,20,.inr [(false,63),(true,1),(false,3),(true,10),(false,11),(true,3),(false,9),(true,1)],[]⟩,
  ⟨6,8,1,18615486,54,.inr [(false,2),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,1)],[1, 6, 35, 204, 1189, 6930, 40391, 235416, 1372105, 7997214]⟩,
  ⟨6,8,2,18615486,54,.inl 4,[]⟩,
  ⟨6,8,3,18615486,54,.inr [(false,1),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1)],[]⟩,
  ⟨6,8,6,18615486,54,.inr [(false,1),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,2)],[]⟩,
  ⟨6,1000,1,497957,54,.inr [(false,31),(true,1),(false,1),(true,1),(false,1),(true,1),(false,6),(true,2),(false,2),(true,15),(false,2),(true,2),(false,6),(true,1),(false,1),(true,1)],[]⟩,
  ⟨6,1000,2,497957,54,.inr [(false,22),(true,2),(false,1),(true,3),(false,2),(true,1),(false,1),(true,10),(false,1),(true,1),(false,2),(true,3),(false,1),(true,2),(false,11)],[]⟩,
  ⟨6,1000,3,497957,54,.inr [(false,18),(true,3),(false,1),(true,7),(false,1),(true,2),(false,13),(true,2),(false,1),(true,7),(false,1),(true,3),(false,3)],[]⟩,
  ⟨6,1000,6,497957,54,.inr [(false,12),(true,1),(false,10),(true,9),(false,1),(true,1),(false,2),(true,4),(false,6),(true,4),(false,2),(true,1),(false,1)],[]⟩,
  ⟨6,2744,1,233562,54,.inr [(false,52),(true,2),(false,1),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,2),(false,1),(true,4),(false,1),(true,1),(false,12),(true,1),(false,1),(true,1)],[]⟩,
  ⟨6,2744,2,233562,54,.inr [(false,37),(true,24),(false,1),(true,2),(false,7),(true,1),(false,8),(true,2),(false,1),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨6,2744,3,233562,54,.inr [(false,30),(true,4),(false,9),(true,3),(false,3),(true,5),(false,1),(true,21),(false,1),(true,3)],[]⟩,
  ⟨6,2744,6,233562,54,.inr [(false,21),(true,2),(false,1),(true,1),(false,2),(true,7),(false,1),(true,1),(false,1),(true,2),(false,1),(true,4),(false,2),(true,2),(false,6),(true,1)],[]⟩,
  ⟨6,10648,1,84477,54,.inr [(false,103),(true,5),(false,3),(true,2),(false,16),(true,1),(false,3),(true,3),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨6,10648,2,84477,54,.inr [(false,72),(true,1),(false,28),(true,5),(false,5),(true,1),(false,1),(true,1),(false,3),(true,3),(false,2)],[]⟩,
  ⟨6,10648,3,84477,54,.inr [(false,59),(true,1),(false,1),(true,2),(false,1),(true,3),(false,2),(true,27),(false,17),(true,1),(false,1)],[]⟩,
  ⟨6,10648,6,84477,54,.inr [(false,42),(true,7),(false,1),(true,7),(false,1),(true,5),(false,3),(true,1),(false,1),(true,1),(false,1),(true,10)],[]⟩,
  ⟨6,17576,1,58009,54,.inr [(false,132),(true,1),(false,1),(true,2),(false,1),(true,5),(false,1),(true,10),(false,1),(true,2),(false,10),(true,3)],[]⟩]

private theorem pellChunk14_ok : pellChunk14.all PellRow.ok = true := by decide +kernel

private def pellChunk15 : List PellRow := [
  ⟨6,17576,2,58009,54,.inr [(false,93),(true,1),(false,2),(true,1),(false,10),(true,3),(false,1),(true,1),(false,2),(true,1),(false,1),(true,29)],[]⟩,
  ⟨6,17576,3,58009,54,.inr [(false,76),(true,1),(false,1),(true,5),(false,2),(true,6),(false,5),(true,15),(false,1),(true,1),(false,1)],[]⟩,
  ⟨6,17576,6,58009,54,.inr [(false,54),(true,8),(false,9),(true,6),(false,1),(true,1),(false,13),(true,1),(false,1),(true,1)],[]⟩,
  ⟨6,39304,1,31722,54,.inr [(false,198),(true,3),(false,1),(true,25),(false,1),(true,2),(false,6),(true,3),(false,1),(true,2),(false,1)],[]⟩,
  ⟨6,39304,2,31722,54,.inr [(false,140),(true,5),(false,2),(true,1),(false,1),(true,2),(false,1),(true,3),(false,1),(true,1),(false,1),(true,14),(false,1)],[]⟩,
  ⟨6,39304,3,31722,54,.inr [(false,114),(true,2),(false,5),(true,1),(false,11),(true,2),(false,2),(true,1),(false,1),(true,7),(false,2)],[]⟩,
  ⟨6,39304,6,31722,54,.inr [(false,80),(true,1),(false,14),(true,1),(false,2),(true,23),(false,1),(true,15),(false,1)],[]⟩,
  ⟨6,54872,1,24698,54,.inr [(false,234),(true,4),(false,27),(true,3),(false,4),(true,5),(false,1),(true,1)],[]⟩,
  ⟨6,54872,2,24698,54,.inr [(false,165),(true,1),(false,1),(true,1),(false,3),(true,4),(false,3),(true,21),(false,1),(true,3),(false,1)],[]⟩,
  ⟨6,54872,3,24698,54,.inr [(false,135),(true,4),(false,8),(true,1),(false,2),(true,161),(false,1)],[]⟩,
  ⟨6,54872,6,24698,54,.inr [(false,95),(true,1),(false,1),(true,1),(false,2),(true,2),(false,7),(true,1),(false,1),(true,1),(false,17),(true,2)],[]⟩,
  ⟨6,97336,1,16068,54,.inr [(false,311),(true,1),(false,76),(true,1),(false,205)],[78]⟩,
  ⟨6,97336,2,16068,54,.inr [(false,220),(true,1),(false,1),(true,1),(false,1),(true,4),(false,4),(true,39),(false,1),(true,3)],[]⟩,
  ⟨6,97336,3,16068,54,.inr [(false,180),(true,7),(false,1),(true,16),(false,1),(true,5),(false,2),(true,1),(false,5)],[]⟩,
  ⟨6,97336,6,16068,54,.inr [(false,127),(true,2),(false,1),(true,2),(false,1),(true,1),(false,14),(true,8),(false,1),(true,1),(false,2)],[]⟩,
  ⟨7,3,1,2421582,20,.inr [(false,1),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1),(false,2),(true,1)],[1, 4, 15, 56, 209, 780, 2911, 10864, 40545, 151316, 564719, 2107560]⟩,
  ⟨7,3,2,2421582,20,.inr [(false,1),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,4),(false,2),(true,2)],[]⟩,
  ⟨7,3,3,2421582,20,.inl 3,[]⟩,
  ⟨7,3,6,2421582,20,.inr [(true,1),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(false,1)],[]⟩,
  ⟨7,375,1,216592,20,.inr [(false,19),(true,2),(false,1),(true,2),(false,1),(true,5),(false,1),(true,2),(false,1),(true,2),(false,38),(true,2),(false,1),(true,1)],[781]⟩,
  ⟨7,375,2,216592,20,.inr [(false,13),(true,1),(false,2),(true,3),(false,1),(true,7),(false,18),(true,7),(false,1),(true,3),(false,2),(true,1)],[]⟩,
  ⟨7,375,3,216592,20,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,2)],[]⟩,
  ⟨7,375,6,216592,20,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1)],[]⟩,
  ⟨7,1029,1,130753,20,.inr [(false,32),(true,12),(false,1),(true,4),(false,2),(true,2),(false,1),(true,3),(false,15),(true,1),(false,3)],[]⟩,
  ⟨7,1029,2,130753,20,.inr [(false,22),(true,1),(false,2),(true,6),(false,1),(true,1),(false,1),(true,4),(false,8),(true,30),(false,1)],[]⟩,
  ⟨7,1029,3,130753,20,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,2)],[]⟩,
  ⟨7,1029,6,130753,20,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,32)],[]⟩]

private theorem pellChunk15_ok : pellChunk15.all PellRow.ok = true := by decide +kernel

private def pellChunk16 : List PellRow := [
  ⟨7,3993,1,66375,20,.inr [(false,63),(true,5),(false,3),(true,1),(false,7),(true,7),(false,3),(true,3),(false,1),(true,1),(false,1)],[]⟩,
  ⟨7,3993,2,66375,20,.inr [(false,44),(true,1),(false,2),(true,6),(false,1),(true,4),(false,2),(true,1),(false,1),(true,5),(false,5),(true,1),(false,2)],[]⟩,
  ⟨7,3993,3,66375,20,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6)],[]⟩,
  ⟨7,3993,6,66375,20,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,3)],[]⟩,
  ⟨7,6591,1,51663,20,.inr [(false,81),(true,5),(false,2),(true,2),(false,6),(true,11),(false,2),(true,3),(false,1),(true,2)],[]⟩,
  ⟨7,6591,2,51663,20,.inr [(false,57),(true,2),(false,2),(true,5),(false,1),(true,4),(false,6),(true,1),(false,3),(true,11)],[]⟩,
  ⟨7,6591,3,51663,20,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,13)],[]⟩,
  ⟨7,6591,6,51663,20,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1)],[]⟩,
  ⟨7,14739,1,34548,20,.inr [(false,121),(true,2),(false,2),(true,8),(false,1),(true,15),(false,3),(true,2),(false,2),(true,2)],[]⟩,
  ⟨7,14739,2,34548,20,.inr [(false,85),(true,1),(false,5),(true,2),(false,15),(true,1),(false,8),(true,10),(false,1)],[]⟩,
  ⟨7,14739,3,34548,20,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,1)],[]⟩,
  ⟨7,14739,6,34548,20,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,1)],[]⟩,
  ⟨7,20577,1,29239,20,.inr [(false,143),(true,2),(false,4),(true,4),(false,1),(true,9),(false,11),(true,1),(false,4)],[]⟩,
  ⟨7,20577,2,29239,20,.inr [(false,101),(true,2),(false,3),(true,5),(false,3),(true,1),(false,2),(true,13),(false,5)],[]⟩,
  ⟨7,20577,3,29239,20,.inr [(false,82),(true,1),(false,4),(true,1),(false,1),(true,8),(false,1),(true,1),(false,1),(true,10),(false,2),(true,1),(false,1),(true,1)],[]⟩,
  ⟨7,20577,6,29239,20,.inr [(false,58),(true,1),(false,1),(true,3),(false,1),(true,1),(false,6),(true,3),(false,17),(true,1),(false,2),(true,1)],[]⟩,
  ⟨7,24,1,856158,54,.inr [(false,4),(true,1),(false,8),(true,1),(false,8),(true,1),(false,8),(true,1),(false,8),(true,1),(false,8),(true,1),(false,8)],[1, 10, 99, 980, 9701, 96030]⟩,
  ⟨7,24,2,856158,54,.inr [(false,3),(true,2),(false,6),(true,2),(false,6),(true,2),(false,6),(true,2),(false,6),(true,2),(false,6),(true,1)],[]⟩,
  ⟨7,24,3,856158,54,.inr [(false,2),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,2)],[]⟩,
  ⟨7,24,6,856158,54,.inl 12,[]⟩,
  ⟨7,3000,1,76577,54,.inr [(false,54),(true,1),(false,3),(true,2),(false,1),(true,1),(false,3),(true,1),(false,3),(true,1),(false,3),(true,1),(false,1),(true,2),(false,3),(true,1)],[46561]⟩,
  ⟨7,3000,2,76577,54,.inr [(false,38),(true,1),(false,2),(true,1),(false,2),(true,2),(false,1),(true,6),(false,2),(true,1),(false,18),(true,1),(false,2),(true,1)],[]⟩,
  ⟨7,3000,3,76577,54,.inr [(false,31),(true,1),(false,1),(true,1),(false,1),(true,1),(false,6),(true,2),(false,2),(true,15),(false,2),(true,2),(false,3)],[]⟩,
  ⟨7,3000,6,76577,54,.inr [(false,22),(true,2),(false,1),(true,3),(false,2),(true,1),(false,1),(true,10),(false,1),(true,1),(false,2),(true,3),(false,1),(true,2),(false,1)],[]⟩,
  ⟨7,8232,1,46228,54,.inr [(false,90),(true,1),(false,2),(true,1),(false,2),(true,2),(false,3),(true,3),(false,1),(true,1),(false,3),(true,7),(false,2)],[]⟩,
  ⟨7,8232,2,46228,54,.inr [(false,64),(true,6),(false,2),(true,2),(false,4),(true,1),(false,2),(true,1),(false,1),(true,1),(false,7),(true,2),(false,1)],[]⟩,
  ⟨7,8232,3,46228,54,.inr [(false,52),(true,2),(false,1),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,2),(false,1),(true,4),(false,1),(true,1),(false,11)],[]⟩]

private theorem pellChunk16_ok : pellChunk16.all PellRow.ok = true := by decide +kernel

private def pellChunk17 : List PellRow := [
  ⟨7,8232,6,46228,54,.inr [(false,37),(true,24),(false,1),(true,2),(false,7),(true,1),(false,8),(true,2),(false,1),(true,1),(false,1)],[]⟩,
  ⟨7,31944,1,23467,54,.inr [(false,178),(true,1),(false,2),(true,1),(false,2),(true,4),(false,1),(true,8),(false,2),(true,1),(false,5),(true,2)],[]⟩,
  ⟨7,31944,2,23467,54,.inr [(false,126),(true,2),(false,1),(true,1),(false,1),(true,2),(false,3),(true,1),(false,1),(true,3),(false,6),(true,1),(false,1),(true,2)],[]⟩,
  ⟨7,31944,3,23467,54,.inr [(false,103),(true,5),(false,3),(true,2),(false,16),(true,1),(false,3),(true,3),(false,1),(true,1)],[]⟩,
  ⟨7,31944,6,23467,54,.inr [(false,72),(true,1),(false,28),(true,5),(false,5),(true,1),(false,1),(true,1),(false,3),(true,2)],[]⟩,
  ⟨7,52728,1,18265,54,.inr [(false,229),(true,1),(false,1),(true,1),(false,2),(true,19),(false,1),(true,1),(false,2),(true,4),(false,1),(true,3)],[]⟩,
  ⟨7,52728,2,18265,54,.inr [(false,162),(true,2),(false,1),(true,2),(false,2),(true,1),(false,2),(true,1),(false,1),(true,5),(false,4),(true,1),(false,1),(true,1)],[]⟩,
  ⟨7,52728,3,18265,54,.inr [(false,132),(true,1),(false,1),(true,2),(false,1),(true,5),(false,1),(true,10),(false,1),(true,2),(false,10)],[]⟩,
  ⟨7,52728,6,18265,54,.inr [(false,93),(true,1),(false,2),(true,1),(false,10),(true,3),(false,1),(true,1),(false,2),(true,1),(false,1),(true,9)],[]⟩,
  ⟨8,125,1,375149,1,.inr [(false,11),(true,5),(false,1),(true,1),(false,5),(true,22),(false,5),(true,1),(false,1),(true,5),(false,4)],[83204]⟩,
  ⟨8,125,2,375149,1,.inr [(false,7),(true,1),(false,9),(true,1),(false,1),(true,1),(false,1),(true,9),(false,1),(true,14),(false,1),(true,9),(false,1),(true,1),(false,1)],[]⟩,
  ⟨8,125,3,375149,1,.inr [(false,6),(true,2),(false,5),(true,19),(false,5),(true,2),(false,12),(true,2),(false,5)],[]⟩,
  ⟨8,125,6,375149,1,.inr [(false,4),(true,1),(false,1),(true,3),(false,2),(true,1),(false,1),(true,2),(false,54),(true,2),(false,1),(true,1),(false,2),(true,3),(false,1)],[101]⟩,
  ⟨8,343,1,226471,1,.inr [(false,18),(true,1),(false,1),(true,11),(false,1),(true,5),(false,3),(true,1),(false,17),(true,1),(false,3),(true,4)],[]⟩,
  ⟨8,343,2,226471,1,.inr [(false,13),(true,10),(false,2),(true,3),(false,1),(true,1),(false,4),(true,5),(false,52),(true,1)],[3977]⟩,
  ⟨8,343,3,226471,1,.inr [(false,10),(true,1),(false,2),(true,3),(false,1),(true,15),(false,3),(true,1),(false,2),(true,2),(false,4),(true,1),(false,6)],[]⟩,
  ⟨8,343,6,226471,1,.inr [(false,7),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1),(false,2),(true,1),(false,2),(true,90),(false,1)],[]⟩,
  ⟨8,1331,1,114966,1,.inr [(false,36),(true,2),(false,14),(true,10),(false,2),(true,1),(false,4),(true,1),(false,1),(true,6),(false,1)],[]⟩,
  ⟨8,1331,2,114966,1,.inr [(false,25),(true,1),(false,3),(true,1),(false,13),(true,1),(false,16),(true,3),(false,1),(true,3),(false,4),(true,1)],[]⟩,
  ⟨8,1331,3,114966,1,.inr [(false,21),(true,15),(false,1),(true,3),(false,2),(true,2),(false,1),(true,1),(false,1),(true,3),(false,3),(true,6)],[]⟩,
  ⟨8,1331,6,114966,1,.inr [(false,14),(true,1),(false,8),(true,2),(false,3),(true,1),(false,2),(true,6),(false,1),(true,1),(false,17),(true,1)],[]⟩,
  ⟨8,2197,1,89483,1,.inr [(false,46),(true,1),(false,6),(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,2),(false,3),(true,23)],[]⟩,
  ⟨8,2197,2,89483,1,.inr [(false,33),(true,6),(false,1),(true,25),(false,1),(true,1),(false,1),(true,11),(false,2),(true,1),(false,1),(true,2)],[]⟩,
  ⟨8,2197,3,89483,1,.inr [(false,27),(true,16),(false,4),(true,1),(false,1),(true,2),(false,1),(true,3),(false,6),(true,1),(false,3),(true,1)],[]⟩,
  ⟨8,2197,6,89483,1,.inr [(false,19),(true,7),(false,2),(true,1),(false,1),(true,1),(false,1),(true,1),(false,20),(true,3),(false,1),(true,6)],[]⟩,
  ⟨8,4913,1,59839,1,.inr [(false,70),(true,10),(false,1),(true,3),(false,2),(true,8),(false,3),(true,7),(false,3)],[]⟩,
  ⟨8,4913,2,59839,1,.inr [(false,49),(true,1),(false,1),(true,3),(false,2),(true,6),(false,5),(true,1),(false,5),(true,1),(false,3),(true,2),(false,1)],[]⟩]

private theorem pellChunk17_ok : pellChunk17.all PellRow.ok = true := by decide +kernel

private def pellChunk18 : List PellRow := [
  ⟨8,4913,3,59839,1,.inr [(false,40),(true,2),(false,7),(true,2),(false,1),(true,47),(false,1),(true,7),(false,2),(true,1)],[]⟩,
  ⟨8,4913,6,59839,1,.inr [(false,28),(true,1),(false,1),(true,1),(false,1),(true,2),(false,48),(true,1),(false,2),(true,30)],[]⟩,
  ⟨8,27,1,807194,21,.inr [(false,5),(true,5),(false,10),(true,5),(false,10),(true,5),(false,10),(true,5)],[5, 260, 13515, 702520]⟩,
  ⟨8,27,2,807194,21,.inr [(false,3),(true,1),(false,2),(true,14),(false,2),(true,1),(false,6),(true,1),(false,2),(true,14),(false,2),(true,1),(false,5)],[]⟩,
  ⟨8,27,3,807194,21,.inl 9,[]⟩,
  ⟨8,27,6,807194,21,.inr [(false,2),(true,8),(false,4),(true,8),(false,4),(true,8),(false,4),(true,8),(false,2)],[]⟩,
  ⟨8,3375,1,72197,21,.inr [(false,58),(true,10),(false,1),(true,1),(false,4),(true,8),(false,12),(true,1),(false,3),(true,1)],[]⟩,
  ⟨8,3375,2,72197,21,.inr [(false,41),(true,12),(false,1),(true,1),(false,1),(true,2),(false,5),(true,1),(false,2),(true,2),(false,3),(true,1),(false,3)],[]⟩,
  ⟨8,3375,3,72197,21,.inr [(false,33),(true,1),(false,1),(true,5),(false,1),(true,1),(false,2),(true,7),(false,16),(true,1),(false,1),(true,1),(false,2)],[]⟩,
  ⟨8,3375,6,72197,21,.inr [(false,23),(true,1),(false,2),(true,1),(false,1),(true,6),(false,1),(true,2),(false,1),(true,1),(false,1),(true,4),(false,1),(true,1),(false,1),(true,2),(false,1),(true,1)],[]⟩,
  ⟨8,9261,1,43584,21,.inr [(false,96),(true,4),(false,3),(true,1),(false,2),(true,9),(false,3),(true,1),(false,4),(true,1),(false,1),(true,1)],[]⟩,
  ⟨8,9261,2,43584,21,.inr [(false,68),(true,20),(false,1),(true,13),(false,2),(true,1),(false,2),(true,9),(false,1)],[]⟩,
  ⟨8,9261,3,43584,21,.inr [(false,55),(true,1),(false,1),(true,3),(false,1),(true,1),(false,1),(true,1),(false,2),(true,2),(false,1),(true,1),(false,5),(true,1),(false,1),(true,2),(false,1)],[]⟩,
  ⟨8,9261,6,43584,21,.inr [(false,39),(true,3),(false,2),(true,11),(false,1),(true,1),(false,1),(true,15),(false,10)],[]⟩,
  ⟨8,35937,1,22125,21,.inr [(false,189),(true,1),(false,1),(true,3),(false,23),(true,2),(false,2),(true,3),(false,2),(true,1),(false,1)],[]⟩,
  ⟨8,35937,2,22125,21,.inr [(false,134),(true,21),(false,2),(true,3),(false,1),(true,16),(false,1),(true,1),(false,2)],[]⟩,
  ⟨8,35937,3,22125,21,.inr [(false,109),(true,2),(false,4),(true,2),(false,1),(true,2),(false,1),(true,3),(false,1),(true,1),(false,1),(true,5),(false,1),(true,1)],[]⟩,
  ⟨8,35937,6,22125,21,.inr [(false,77),(true,2),(false,1),(true,1),(false,4),(true,3),(false,5),(true,2),(false,2),(true,1),(false,2),(true,2)],[]⟩,
  ⟨8,59319,1,17221,21,.inr [(false,243),(true,1),(false,1),(true,4),(false,19),(true,3),(false,1),(true,4),(false,2),(true,1)],[]⟩,
  ⟨8,59319,2,17221,21,.inr [(false,172),(true,4),(false,1),(true,1),(false,3),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1),(true,2),(false,2),(true,3)],[]⟩,
  ⟨8,59319,3,17221,21,.inr [(false,140),(true,1),(false,1),(true,1),(false,1),(true,1),(false,1),(true,4),(false,1),(true,2),(false,4),(true,3),(false,1),(true,3)],[]⟩,
  ⟨8,59319,6,17221,21,.inr [(false,99),(true,2),(false,3),(true,8),(false,1),(true,1),(false,4),(true,3),(false,1),(true,3),(false,1)],[]⟩,
  ⟨8,8,1,1482910,9,.inr [(false,2),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,1)],[1, 6, 35, 204, 1189, 6930, 40391, 235416, 1372105]⟩,
  ⟨8,8,2,1482910,9,.inl 4,[]⟩,
  ⟨8,8,3,1482910,9,.inr [(false,1),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1),(false,1),(true,1),(false,2),(true,1)],[]⟩,
  ⟨8,8,6,1482910,9,.inr [(false,1),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,6),(false,2),(true,2)],[]⟩,
  ⟨8,1000,1,132635,9,.inr [(false,31),(true,1),(false,1),(true,1),(false,1),(true,1),(false,6),(true,2),(false,2),(true,15),(false,2),(true,2),(false,5)],[]⟩]

private theorem pellChunk18_ok : pellChunk18.all PellRow.ok = true := by decide +kernel

private def pellChunk19 : List PellRow := [
  ⟨8,1000,2,132635,9,.inr [(false,22),(true,2),(false,1),(true,3),(false,2),(true,1),(false,1),(true,10),(false,1),(true,1),(false,2),(true,3),(false,1),(true,2),(false,2)],[]⟩,
  ⟨8,1000,3,132635,9,.inr [(false,18),(true,3),(false,1),(true,7),(false,1),(true,2),(false,13),(true,2),(false,1),(true,7),(false,1),(true,2)],[]⟩,
  ⟨8,1000,6,132635,9,.inr [(false,12),(true,1),(false,10),(true,9),(false,1),(true,1),(false,2),(true,4),(false,6),(true,4),(false,1)],[]⟩,
  ⟨8,2744,1,80069,9,.inr [(false,52),(true,2),(false,1),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,2),(false,1),(true,4),(false,1),(true,1),(false,12),(true,1)],[]⟩,
  ⟨8,2744,2,80069,9,.inr [(false,37),(true,24),(false,1),(true,2),(false,7),(true,1),(false,8),(true,2),(false,1),(true,1),(false,1),(true,1)],[]⟩,
  ⟨8,2744,3,80069,9,.inr [(false,30),(true,4),(false,9),(true,3),(false,3),(true,5),(false,1),(true,21),(false,1)],[]⟩,
  ⟨8,2744,6,80069,9,.inr [(false,21),(true,2),(false,1),(true,1),(false,2),(true,7),(false,1),(true,1),(false,1),(true,2),(false,1),(true,4),(false,2),(true,2),(false,2)],[]⟩,
  ⟨8,10648,1,40646,9,.inr [(false,103),(true,5),(false,3),(true,2),(false,16),(true,1),(false,3),(true,3),(false,1),(true,2)],[]⟩,
  ⟨8,10648,2,40646,9,.inr [(false,72),(true,1),(false,28),(true,5),(false,5),(true,1),(false,1),(true,1),(false,3),(true,3),(false,1)],[]⟩,
  ⟨8,10648,3,40646,9,.inr [(false,59),(true,1),(false,1),(true,2),(false,1),(true,3),(false,2),(true,27),(false,17),(true,1)],[]⟩,
  ⟨8,10648,6,40646,9,.inr [(false,42),(true,7),(false,1),(true,7),(false,1),(true,5),(false,3),(true,1),(false,1),(true,1),(false,1),(true,4)],[]⟩,
  ⟨8,17576,1,31637,9,.inr [(false,132),(true,1),(false,1),(true,2),(false,1),(true,5),(false,1),(true,10),(false,1),(true,2),(false,10),(true,1)],[]⟩,
  ⟨8,17576,2,31637,9,.inr [(false,93),(true,1),(false,2),(true,1),(false,10),(true,3),(false,1),(true,1),(false,2),(true,1),(false,1),(true,16)],[]⟩,
  ⟨8,17576,3,31637,9,.inr [(false,76),(true,1),(false,1),(true,5),(false,2),(true,6),(false,5),(true,15),(false,1),(true,1)],[]⟩,
  ⟨8,17576,6,31637,9,.inr [(false,54),(true,8),(false,9),(true,6),(false,1),(true,1),(false,13),(true,1),(false,1)],[]⟩,
  ⟨8,216,1,285386,63,.inr [(false,14),(true,1),(false,2),(true,3),(false,2),(true,1),(false,28),(true,1),(false,2),(true,3),(false,2),(true,1),(false,8)],[33, 32010]⟩,
  ⟨8,216,2,285386,63,.inr [(false,10),(true,2),(false,1),(true,1),(false,4),(true,1),(false,1),(true,2),(false,20),(true,2),(false,1),(true,1),(false,4),(true,1),(false,1),(true,1)],[]⟩,
  ⟨8,216,3,285386,63,.inr [(false,8),(true,2),(false,16),(true,2),(false,16),(true,2),(false,16),(true,2),(false,3)],[]⟩,
  ⟨8,216,6,285386,63,.inl 36,[]⟩,
  ⟨8,27000,1,25525,63,.inr [(false,164),(true,3),(false,6),(true,2),(false,1),(true,2),(false,12),(true,1),(false,3),(true,2)],[]⟩,
  ⟨8,27000,2,25525,63,.inr [(false,116),(true,5),(false,3),(true,1),(false,1),(true,1),(false,1),(true,3),(false,1),(true,1),(false,5),(true,1),(false,4)],[]⟩,
  ⟨8,27000,3,25525,63,.inr [(false,94),(true,1),(false,6),(true,1),(false,1),(true,2),(false,7),(true,5),(false,7),(true,2)],[]⟩,
  ⟨8,27000,6,25525,63,.inr [(false,67),(true,12),(false,5),(true,3),(false,1),(true,1),(false,7),(true,1),(false,4),(true,1)],[]⟩,
  ⟨8,74088,1,15409,63,.inr [(false,272),(true,5),(false,4),(true,3),(false,2),(true,1),(false,10),(true,2),(false,2)],[]⟩,
  ⟨8,74088,2,15409,63,.inr [(false,192),(true,2),(false,7),(true,2),(false,1),(true,4),(false,7),(true,1),(false,1),(true,1),(false,2)],[]⟩,
  ⟨8,74088,3,15409,63,.inr [(false,157),(true,6),(false,1),(true,2),(false,6),(true,15),(false,1),(true,1),(false,3)],[]⟩,
  ⟨8,74088,6,15409,63,.inr [(false,111),(true,8),(false,4),(true,2),(false,2),(true,3),(false,2),(true,1),(false,3),(true,1)],[]⟩]

private theorem pellChunk19_ok : pellChunk19.all PellRow.ok = true := by decide +kernel

def pellRows : List PellRow :=
  pellChunk00 ++
  pellChunk01 ++
  pellChunk02 ++
  pellChunk03 ++
  pellChunk04 ++
  pellChunk05 ++
  pellChunk06 ++
  pellChunk07 ++
  pellChunk08 ++
  pellChunk09 ++
  pellChunk10 ++
  pellChunk11 ++
  pellChunk12 ++
  pellChunk13 ++
  pellChunk14 ++
  pellChunk15 ++
  pellChunk16 ++
  pellChunk17 ++
  pellChunk18 ++
  pellChunk19

theorem pellRowsChecked : pellRows.all PellRow.ok = true := by
  simp only [pellRows, List.all_append, Bool.true_and,
    pellChunk00_ok,
    pellChunk01_ok,
    pellChunk02_ok,
    pellChunk03_ok,
    pellChunk04_ok,
    pellChunk05_ok,
    pellChunk06_ok,
    pellChunk07_ok,
    pellChunk08_ok,
    pellChunk09_ok,
    pellChunk10_ok,
    pellChunk11_ok,
    pellChunk12_ok,
    pellChunk13_ok,
    pellChunk14_ok,
    pellChunk15_ok,
    pellChunk16_ok,
    pellChunk17_ok,
    pellChunk18_ok,
    pellChunk19_ok]

theorem pellRowSound (r : PellRow) (hr : r ∈ pellRows) (x y : ℕ)
    (hx : 1 ≤ x) (hu : x ≤ r.R) (hy : 0 < y) (he : r.d*y^2 = r.A*x^2+1) :
    x ∈ r.candidates := by
  have hc := List.all_eq_true.mp pellRowsChecked r hr
  exact List.contains_iff_mem.mp
    (pellSound r.A r.d r.R r.candidates.contains r.cert hc x y hx hu hy he)

theorem pellRowAllowed (r : PellRow) (hr : r ∈ pellRows) (x y : ℕ)
    (hx : 1 ≤ x) (hu : x ≤ r.R) (hy : 0 < y) (he : r.d*y^2 = r.A*x^2+1)
    (hm : r.mask.testBit (x%6) = true) : x ∈ r.allowed :=
  List.mem_filter.mpr ⟨pellRowSound r hr x y hx hu hy he, hm⟩

end Erdos137
