package palette

import "errors"

func relay(sample string, inspect, deliver func(string, []byte) error) error {
	var direction, frame string
	switch sample {
	case "read":
		direction, frame = "request", "GET /swatch HTTP/1.1\r\nHost: colors.invalid\r\n\r\n"
	case "write":
		direction, frame = "request", "POST /palette HTTP/1.1\r\nHost: colors.invalid\r\nContent-Length: 4\r\n\r\nblue"
	case "color":
		direction, frame = "response", "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nblue"
	case "empty":
		direction, frame = "response", "HTTP/1.1 204 No Content\r\n\r\n"
	default:
		return errors.New("unknown palette message")
	}
	wire := []byte(frame)
	if err := inspect(direction, wire); err != nil {
		return err
	}
	return deliver(direction, wire)
}
