"""有线网表和原生回放共享的依赖图分析。"""


def strong_components(dependencies):
    """按依赖图的两个深搜方向求强连通分量。"""
    reverse = {i: [] for i in dependencies}
    for node, parents in dependencies.items():
        for parent in parents:
            reverse[parent].append(node)
    visited = set()
    finished = []
    for root in dependencies:
        if root in visited:
            continue
        stack = [(root, iter(dependencies[root]))]
        visited.add(root)
        while stack:
            node, children = stack[-1]
            child = next(children, None)
            if child is None:
                finished.append(node)
                stack.pop()
            elif child not in visited:
                visited.add(child)
                stack.append((child, iter(dependencies[child])))
    visited.clear()
    groups = []
    for root in reversed(finished):
        if root in visited:
            continue
        stack = [root]
        visited.add(root)
        group = []
        while stack:
            node = stack.pop()
            group.append(node)
            for child in reverse[node]:
                if child not in visited:
                    visited.add(child)
                    stack.append(child)
        groups.append(tuple(sorted(group)))
    return groups
