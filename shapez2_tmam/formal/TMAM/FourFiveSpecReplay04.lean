import TMAM.FourFiveSpecReplay

namespace TMAM.FourFiveSpec

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem replayBatch04_checked : replayBatches[4].all ReplayCase.check = true := by
  decide +kernel

end TMAM.FourFiveSpec
