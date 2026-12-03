import TMAM.FourFiveSpecReplay

namespace TMAM.FourFiveSpec

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem replayBatch09_first_checked : (replayBatches[9].take 12).all ReplayCase.check = true := by
  decide +kernel

end TMAM.FourFiveSpec
