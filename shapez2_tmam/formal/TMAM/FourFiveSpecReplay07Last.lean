import TMAM.FourFiveSpecReplay

namespace TMAM.FourFiveSpec

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem replayBatch07_last_checked : (replayBatches[7].drop 12).all ReplayCase.check = true := by
  decide +kernel

end TMAM.FourFiveSpec
