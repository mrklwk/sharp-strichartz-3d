module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch133
import all Strichartz.RadialCell30Batch133
public import Strichartz.RadialCell30Batch134
import all Strichartz.RadialCell30Batch134
public import Strichartz.RadialCell30Batch135
import all Strichartz.RadialCell30Batch135
public import Strichartz.RadialCell30Batch136
import all Strichartz.RadialCell30Batch136

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band053 : CellBand := ⟨(107/250),(54/125),[
⟨(0/1),(41/200),cell1333⟩,
⟨(41/200),(123/400),cell1334⟩,
⟨(123/400),(287/800),cell1335⟩,
⟨(287/800),(41/100),cell1336⟩,
⟨(41/100),(87/200),cell1337⟩,
⟨(87/200),(179/400),cell1338⟩,
⟨(179/400),(23/50),cell1339⟩,
⟨(23/50),(47/100),cell1340⟩,
⟨(47/100),(12/25),cell1341⟩,
⟨(12/25),(97/200),cell1342⟩,
⟨(97/200),(49/100),cell1343⟩,
⟨(49/100),(99/200),cell1344⟩,
⟨(99/200),(1/2),cell1345⟩,
⟨(1/2),(81/160),cell1346⟩,
⟨(81/160),(41/80),cell1347⟩,
⟨(41/80),(83/160),cell1348⟩,
⟨(83/160),(21/40),cell1349⟩,
⟨(21/40),(17/32),cell1350⟩,
⟨(17/32),(43/80),cell1351⟩,
⟨(43/80),(87/160),cell1352⟩,
⟨(87/160),(54687/100000),cell1353⟩,
⟨(54687/100000),(11/20),cell1354⟩,
⟨(11/20),(89/160),cell1355⟩,
⟨(89/160),(9/16),cell1356⟩,
⟨(9/16),(91/160),cell1357⟩,
⟨(91/160),(23/40),cell1358⟩,
⟨(23/40),(93/160),cell1359⟩,
⟨(93/160),(47/80),cell1360⟩,
⟨(47/80),(19/32),cell1361⟩,
⟨(19/32),(3/5),cell1362⟩,
⟨(3/5),(31/50),cell1363⟩,
⟨(31/50),(16/25),cell1364⟩,
⟨(16/25),(33/50),cell1365⟩,
⟨(33/50),(17/25),cell1366⟩,
⟨(17/25),(37/50),cell1367⟩,
⟨(37/50),(4/5),cell1368⟩,
⟨(4/5),(1/1),cell1369⟩]⟩
theorem band053_valid : ∀c∈band053.value,c.value.Valid := by
  simp only [band053, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1333_valid,cell1334_valid,cell1335_valid,cell1336_valid,cell1337_valid,cell1338_valid,cell1339_valid,cell1340_valid,cell1341_valid,cell1342_valid,cell1343_valid,cell1344_valid,cell1345_valid,cell1346_valid,cell1347_valid,cell1348_valid,cell1349_valid,cell1350_valid,cell1351_valid,cell1352_valid,cell1353_valid,cell1354_valid,cell1355_valid,cell1356_valid,cell1357_valid,cell1358_valid,cell1359_valid,cell1360_valid,cell1361_valid,cell1362_valid,cell1363_valid,cell1364_valid,cell1365_valid,cell1366_valid,cell1367_valid,cell1368_valid,cell1369_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
