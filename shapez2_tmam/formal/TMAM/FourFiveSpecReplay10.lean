import TMAM.FourFiveSpecReplay

namespace TMAM.FourFiveSpec

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem replayBatch10_first_checked : (replayBatches[10].take 12).all ReplayCase.check = true := by
  decide +kernel

end TMAM.FourFiveSpec
