def strip_comments(source):
    result, index, depth, quoted = [], 0, 0, False
    while index < len(source):
        pair = source[index:index + 2]
        if depth:
            if pair == '/-':
                depth += 1
                index += 2
            elif pair == '-/':
                depth -= 1
                index += 2
            else:
                if source[index] == '\n':
                    result.append('\n')
                index += 1
        elif quoted:
            if source[index] == '\\':
                index += 2
            elif source[index] == '"':
                quoted = False
                index += 1
            else:
                index += 1
        elif pair == '/-':
            depth = 1
            index += 2
        elif pair == '--':
            end = source.find('\n', index)
            index = len(source) if end == -1 else end
        elif source[index] == '"':
            quoted = True
            result.append(' ')
            index += 1
        else:
            result.append(source[index])
            index += 1
    if depth or quoted:
        raise ValueError('Unterminated Lean comment/string')
    return ''.join(result)
