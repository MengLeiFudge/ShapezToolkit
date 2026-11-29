"""六象限四、五层的局部半形构造与完整目标逆推。"""

from functools import cache

from .construct import Constructor, Result
from .inverse import pin_predecessors
from .physics import EMPTY, PIN, Rules, Shape
from .prefix_closure import stack_predecessors
from .recipe import Recipe
from .support import in_support_class


class Solver6:
    """直接制造所需三列半形，按尾部顶针次数递增搜索。"""

    def __init__(self, rules: Rules | None = None):
        self.rules = rules or Rules(6, 4)
        if self.rules.quadrants != 6 or self.rules.height not in (4, 5):
            raise ValueError("六象限完整逆推支持共同制造上限四层或五层")
        self.constructor = Constructor(self.rules)
        self.builder = self.constructor.builder

    @staticmethod
    def _spine(rows: tuple[tuple[str, ...], ...], start: int) -> int | None:
        """识别 03-13 的无针环骨架并返回晶脊在半面内的偏移。"""
        low, middle, high = rows[2][start:start + 3], rows[3][start:start + 3], rows[4][start:start + 3]
        if middle[1] != EMPTY or any(cell in (EMPTY, PIN) for cell in (*low, *high)):
            return None
        for side in (0, 2):
            inner = 2 - side
            if all(row[side][0] == "c" for row in (low, middle, high)) and middle[inner] not in (EMPTY, PIN):
                if middle[inner][0] != "c" or (low[inner][0] != "c" and high[inner][0] != "c"):
                    return side
        return None

    def _unstable(self, target: Shape) -> Recipe | None:
        if len(target.layers) != 5 or any(cell != EMPTY for cell in target.layers[1]):
            return None
        for start in range(3):
            aligned = self.rules.rotate(target, -start).layers
            spine = self._spine(aligned, 0)
            if spine is not None and spine == self._spine(aligned, 3):
                source = self.constructor.paired_halves(target, start)
                if source is not None:
                    return source
        return None

    def solve(self, target: Shape) -> Result:
        self.constructor.halves.clear()
        rejected = self.constructor.check_target(target)
        if rejected is not None:
            return rejected
        five_layers = self.rules.height == 5
        if five_layers:
            cells = self.rules.cells(target)
            if self.rules.stationary(cells) != cells.keys():
                recipe = self._unstable(target)
                if recipe is not None:
                    return Result("solved", recipe, "同向无针环骨架交换")
                return Result("unsolvable", None, "五层失稳目标须为同向无针环骨架的交换结果")
        elif not in_support_class(self.rules, target):
            return Result("unsolvable", None, "六象限四层可制作图形必须通地或受含针环支撑")
        crystal_layers = [z for z, row in enumerate(target.layers) if any(cell[0] == "c" for cell in row)]
        if not crystal_layers:
            recipe = self.builder.noncrystal(target)
            assert recipe is not None
            return Result("solved", recipe, "无晶体按层构造")

        # 顶针只提高保留晶体。若所有保留晶体原来触地，可改用零尾针起点。
        # 五层只有第 4 层含保留晶体时还需检查两次尾针，见参考卷 07-14。
        pin_bound = min(2 if 4 in crystal_layers else 1, crystal_layers[0], max(0, crystal_layers[-1] - 1))
        for column in zip(*target.layers):
            bottom = next((z for z, cell in enumerate(column) if cell[0] == "c"), None)
            if bottom is not None:
                below = column[:bottom]
                ordinary = sum(cell not in (EMPTY, PIN) for cell in below)
                pin_bound = min(pin_bound, bottom - ordinary - int(EMPTY in below))

        @cache
        def search(goal: Shape, pins: int) -> Recipe | None:
            if pins and any(cell[0] == "c" for row in goal.layers[:pins] for cell in row):
                return None
            for before_stack in stack_predecessors(self.rules, goal, allow_needle_free_cycles=five_layers and pins == 0):
                if pins == 0:
                    for start in range(self.rules.quadrants // 2):
                        source = self.constructor.paired_halves(before_stack, start)
                        if source is not None:
                            break
                    else:
                        continue
                else:
                    for before_pin in pin_predecessors(self.rules, before_stack):
                        previous = search(before_pin, pins - 1)
                        if previous is not None:
                            source = self.builder.apply("pin", previous)
                            break
                    else:
                        continue
                result = self.builder.append_noncrystal(source, goal)
                if result is None:
                    raise RuntimeError("通过前缀判据的六象限制造树未能追加到目标")
                return result
            return None

        for pins in range(pin_bound + 1):
            recipe = search(target, pins)
            if recipe is not None:
                return Result("solved", recipe, "三列半形构造及有界顶针逆推")
        return Result("unsolvable", None, "已核对三条切向和深度界内的全部顶针与堆叠尾部")
