package palette;

import org.apache.struts.action.ActionErrors;
import org.apache.struts.action.ActionMapping;
import javax.servlet.http.HttpServletRequest;

public class TonalServlet extends org.apache.struts.validator.ValidatorForm {
    @Override
    public ActionErrors validate(ActionMapping mapping, HttpServletRequest request) {
        return super.validate(mapping, (javax.servlet.ServletRequest) request);
    }
}
