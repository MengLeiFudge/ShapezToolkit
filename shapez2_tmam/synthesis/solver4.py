"""四象限完整目标逆推，直接构造所需半形。"""

from typing import Iterator

from .construct import Constructor, Result
from .inverse import PinFamily, pin_families, pin_predecessors
from .physics import EMPTY, PIN, Rules, Shape
from .pin_constraints import pin_base_possible, pin_prefix_limits
from .prefix_closure import minimal_start, stack_predecessors
from .recipe import Recipe
from .support import in_support_class


class Solver4:
    """穷尽有限 S/顶针尾部，不设置会将未完成搜索误报为不可解的预算。"""

    def __init__(self, rules: Rules | None = None, *, certificate_first: bool = False):
        """五层模式可用静止组及块支撑判据代替族的正向顶针检查。"""
        self.rules = rules or Rules(4)
        if self.rules.quadrants != 4:
            raise ValueError("四象限完整尾部求解需要四列输入")
        self.constructor = Constructor(self.rules)
        self.builder = self.constructor.builder
        self.certificate_first = certificate_first

    def predecessors(self, target: Shape, *, grounded: bool = False) -> Iterator[Shape]:
        """按非空格前缀生成K中的S前态，保留原层号与全部晶体。"""
        return stack_predecessors(self.rules, target, grounded=grounded)

    def _finish(self, source: Recipe, target: Shape) -> Recipe:
        """把已证明可制作的 S 前态按层追加；失配表示内部证明实现不一致。"""
        result = self.builder.append_noncrystal(source, target)
        if result is None:
            raise RuntimeError("已接受 S 判据及可制作前态，但逐层追加未生成目标")
        return result

    def solve(self, target: Shape) -> Result:
        """返回合法制造树或穷尽后的不可制作；未界定供料颜色仍为 unknown。"""
        self.constructor.halves.clear()
        rejected = self.constructor.check_target(target)
        if rejected is not None:
            return rejected
        if not in_support_class(self.rules, target):
            return Result("unsolvable", None, "四象限可制作图形必须通地或受含针环支撑")
        crystal_layers = [z for z, row in enumerate(target.layers) if any(cell[0] == "c" for cell in row)]
        pin_bound = min(crystal_layers[0], max(0, crystal_layers[-1] - 1)) if crystal_layers else 0
        if self.rules.height in (4, 5):
            # 五层只有第 4 层含保留晶体时还需检查两次尾针，见参考卷 07-14。
            pin_bound = min(pin_bound, 2 if 4 in crystal_layers else 1)
        if self.rules.height > 5:
            for column in zip(*target.layers):
                bottom = next((z for z, cell in enumerate(column) if cell[0] == "c"), None)
                if bottom is not None:
                    below = column[:bottom]
                    ordinary = sum(cell not in (EMPTY, PIN) for cell in below)
                    pin_bound = min(pin_bound, bottom - ordinary - int(EMPTY in below))
        recipe = self._tail(target, remaining_pins=pin_bound)
        if recipe is not None:
            return Result("solved", recipe, "统一双半形起点及有界顶针/逐层追加循环")
        return Result("unsolvable", None, "已穷尽局部半形起点及深度界内的全部顶针与堆叠尾部")

    def _start(self, target: Shape) -> Recipe | None:
        if self.rules.height > 5:
            for prefix in self.predecessors(target):
                for start in range(2):
                    found = self.constructor.paired_halves(prefix, start)
                    if found is not None:
                        return self._finish(found, target)
            return None
        for start in range(2):
            source = minimal_start(self.rules, target, start)
            if source is None:
                continue
            found = self.constructor.paired_halves(source, start)
            if found is None:
                raise RuntimeError("强制前缀闭包已证明A起点，但角构造未生成证书")
            return self._finish(found, target)
        return None

    def _tail(self, target: Shape, *, skip_start: bool = False, remaining_pins: int = 3) -> Recipe | None:
        """检查剩余深度内的全部尾部，余量为零仍完成尚未排除的A→S。"""
        if not skip_start:
            found = self._start(target)
            if found is not None:
                return found
        if remaining_pins <= 0:
            return None
        lowest = min((z for z, row in enumerate(target.layers) if any(cell[0] == "c" for cell in row)), default=0)
        if lowest == 0:
            return None
        five_layers = self.rules.height == 5
        if five_layers:
            limits = pin_prefix_limits(target)
            if min(limits) < 0 or not in_support_class(self.rules, target, grounded=True):
                return None
            pushed_shapes = stack_predecessors(self.rules, target, grounded=True, limits=limits)
        else:
            pushed_shapes = self.predecessors(target)
        for pushed in pushed_shapes:
            if five_layers:
                families = pin_families(self.rules, pushed, check_output=not self.certificate_first)
                recipes = (self._family_recipe(family, lowest, remaining_pins - 1) for family in families)
            else:
                sources = pin_predecessors(self.rules, pushed)
                recipes = (self._tail(source, remaining_pins=remaining_pins - 1) for source in sources)
            for previous in recipes:
                if previous is None:
                    continue
                result = self.builder.apply("pin", previous)
                if result.result != pushed:
                    raise RuntimeError("顶针前态的制造证书未产生指定中间输出")
                return self._finish(result, target)
        return None

    def _family_recipe(self, family: PinFamily, lowest: int, remaining_pins: int) -> Recipe | None:
        """每族共用两次A→S闭包，失败后只恢复成员的Pin尾部。"""
        template = Shape((*family.lower, tuple("cr" if family.top_crystals & (1 << q) else "Cu"
                                              for q in range(4))))
        desired = self.rules.cells(template)
        for start in range(2):
            initial = minimal_start(self.rules, template, start, optional_top=True)
            if initial is None:
                continue
            direct = self.constructor.paired_halves(initial, start)
            if direct is None:
                raise RuntimeError("可选顶格闭包已证明A起点，但角构造未生成证书")
            selected = self.rules.cells(initial)
            completed = self.rules.fold({pos: cell for pos, cell in desired.items()
                                         if pos[0] < 4 or cell[0] == "c" or pos in selected})
            assert completed is not None
            return self._finish(direct, completed)
        if (remaining_pins == 0 or not pin_base_possible(template)
                or not in_support_class(self.rules, template, grounded=True, optional_top=True)):
            return None
        source_lowest = min(z for z, row in enumerate(template.layers) if any(cell[0] == "c" for cell in row))
        if source_lowest >= lowest:
            raise RuntimeError("顶针逆像没有使最低保留晶体严格降低")
        for source in family.members(self.rules):
            previous = self._tail(source, skip_start=True, remaining_pins=remaining_pins)
            if previous is not None:
                return previous
        return None
