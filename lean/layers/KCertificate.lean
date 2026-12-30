import KCover
import KGridVals
import KPack0
import KPack1
import KPack2
import KPack3
import KPack4
import KPack5
import KPack6

namespace Whole.Grid.K
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem tableTotal_ok : Covers 4201 5965 [tableTotal] :=
  Covers.reduce (Covers.join (Covers.join data49_ok (Covers.join data50_ok data51_ok)) (Covers.join (Covers.join data52_ok data53_ok) (Covers.join data54_ok data55_ok))) (by decide +kernel)
end Whole.Grid.K
